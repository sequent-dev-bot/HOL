/* Native counterpart of `pft.sh merge`: selects theorems from binary proof
   traces and writes them with their dependencies as one trace. PFTMerge.sml is
   the reference; both write the same bytes. See pft-cli.md and pft-format.md.

   No command graph is kept. Input is read in blocks of whole commands and
   decoded in place, one file at a time:
     index   first to last file: names, LOAD sources, block offsets
     reach   last to first file: which commands the targets need
     emit    first to last file: write those commands with fresh ids */

#define _XOPEN_SOURCE 700
#define _FILE_OFFSET_BITS 64

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <unistd.h>

#define VERSION "0.1.0"
#define BLOCK ((size_t)1 << 20)

static _Noreturn void die(const char *format, ...)
{
  va_list args;
  va_start(args, format);
  fputs("pft-merge: ", stderr);
  vfprintf(stderr, format, args);
  fputc('\n', stderr);
  va_end(args);
  exit(EXIT_FAILURE);
}

/* --- Growable arrays ----------------------------------------------------- */

#define VEC(T) struct { T *at; size_t n, cap; }

#define RESERVE(v, extra) \
  do { \
    if ((v)->n + (extra) > (v)->cap) \
      (v)->at = grow((v)->at, &(v)->cap, (v)->n + (extra), sizeof *(v)->at); \
  } while (0)

#define PUSH(v, ...) \
  do { RESERVE(v, 1); (v)->at[(v)->n++] = __VA_ARGS__; } while (0)

#define FREE(v) (free((v)->at), (v)->at = NULL, (v)->n = (v)->cap = 0)

static void *grow(void *old, size_t *cap, size_t need, size_t size)
{
  size_t n = *cap + *cap / 2;
  if (n < need) n = need;
  if (n < 16) n = 16;
  void *new = realloc(old, n * size);
  if (!new) die("out of memory");
  *cap = n;
  return new;
}

static void *zeroed(size_t n, size_t size)
{
  void *p = calloc(n ? n : 1, size);
  if (!p) die("out of memory");
  return p;
}

typedef VEC(uint8_t) bytes;

static void put_varint(bytes *b, uint64_t n)
{
  RESERVE(b, 10);
  for (; n >= 0x80; n >>= 7) b->at[b->n++] = (uint8_t)(n | 0x80);
  b->at[b->n++] = (uint8_t)n;
}

static void put_bytes(bytes *b, const void *from, size_t n)
{
  RESERVE(b, n);
  if (n) memcpy(b->at + b->n, from, n);
  b->n += n;
}

static void put_name(bytes *b, const void *name, size_t n)
{
  put_varint(b, n);
  put_bytes(b, name, n);
}

/* --- Dictionaries keyed by bytes ----------------------------------------- */

struct slot {
  uint32_t uses;
  uint32_t tag;    /* reach: is it needed; emit: 0, output id + 1, or SHARED */
};

union value { uint64_t n; struct slot slot; };

struct entry { size_t key, len; union value value; };

struct dict {
  VEC(struct entry) entries;
  bytes keys;
  uint32_t *table;          /* entry index + 1 */
  size_t size;
};

static size_t probe(const struct dict *d, const void *key, size_t len)
{
  const uint8_t *k = key;
  uint64_t h = 0xcbf29ce484222325;
  for (size_t i = 0; i < len; i++) h = (h ^ k[i]) * 0x100000001b3;
  size_t i = (h ^ h >> 32) & (d->size - 1);
  for (; d->table[i]; i = (i + 1) & (d->size - 1)) {
    const struct entry *e = &d->entries.at[d->table[i] - 1];
    if (e->len == len && !memcmp(d->keys.at + e->key, key, len)) break;
  }
  return i;
}

static union value *find(const struct dict *d, const void *key, size_t len)
{
  if (!d->size) return NULL;
  uint32_t e = d->table[probe(d, key, len)];
  return e ? &d->entries.at[e - 1].value : NULL;
}

/* The key's value, zero when new. Valid until the next insertion. */
static union value *insert(struct dict *d, const void *key, size_t len)
{
  if (d->entries.n * 2 >= d->size) {
    d->size = d->size ? d->size * 2 : 64;
    if (d->size > UINT32_MAX) die("too many names");
    free(d->table);
    d->table = zeroed(d->size, sizeof *d->table);
    for (size_t e = 0; e < d->entries.n; e++) {
      const struct entry *old = &d->entries.at[e];
      d->table[probe(d, d->keys.at + old->key, old->len)] = (uint32_t)e + 1;
    }
  }
  size_t i = probe(d, key, len);
  if (!d->table[i]) {
    PUSH(&d->entries, (struct entry){d->keys.n, len, {0}});
    put_bytes(&d->keys, key, len);
    d->table[i] = (uint32_t)d->entries.n;
  }
  return &d->entries.at[d->table[i] - 1].value;
}

static void clear(struct dict *d)
{
  FREE(&d->entries);
  FREE(&d->keys);
  free(d->table);
  *d = (struct dict){0};
}

/* --- Commands ------------------------------------------------------------ */

enum { TY, TM, TH, NAMESPACES };

enum kind { PLAIN, SAVE, LOAD, DELETE, INTRODUCE, INIT, COMPUTE };

/* A signature lists a command's fields in order:
     T M H    the type, term or theorem id it produces
     P        two consecutive theorem ids it produces, given by the first
     t m h    an id it uses
     v        a number
     s        a name
     o k      the name of a type operator or constant it refers to
     y c      the name of a type operator or constant it introduces
     (...)    a counted list
   `needs` are constants a rule uses without naming them. */
struct op { const char *fields; enum kind kind; const char *needs[2]; };

#define AND "bool$/\\"
#define OR "bool$\\/"
#define ALL "bool$!"
#define SOME "bool$?"
#define NOT "bool$~"
#define FALSITY "bool$F"

#define FORMAT_OPS \
  [0x01] = {"Ts", PLAIN, {0}}, \
  [0x02] = {"To(t)", PLAIN, {0}}, \
  [0x03] = {"Mst", PLAIN, {0}}, \
  [0x04] = {"Mkt", PLAIN, {0}}, \
  [0x05] = {"Mmm", PLAIN, {0}}, \
  [0x06] = {"Mmm", PLAIN, {0}}, \
  [0x07] = {"ct", INTRODUCE, {0}}, \
  [0x08] = {"yv", INTRODUCE, {0}}, \
  [0x09] = {"Hms", PLAIN, {0}}, \
  [0x50] = {"sh", SAVE, {0}}, \
  [0x51] = {"Hs", LOAD, {0}}, \
  [0xE0] = {"v", DELETE, {0}}, \
  [0xE1] = {"v", DELETE, {0}}, \
  [0xE2] = {"v", DELETE, {0}}, \
  [0xF0] = {"vv", DELETE, {0}}, \
  [0xF1] = {"vv", DELETE, {0}}, \
  [0xF2] = {"vv", DELETE, {0}}

static const struct op hol4_ops[256] = {
  FORMAT_OPS,
  [0x10] = {"Hm", PLAIN, {0}},                    /* REFL */
  [0x11] = {"Hmm", PLAIN, {0}},                   /* ALPHA */
  [0x12] = {"Hm", PLAIN, {0}},                    /* ASSUME */
  [0x13] = {"Hm", PLAIN, {0}},                    /* BETA_CONV */
  [0x14] = {"Hhh", PLAIN, {0}},                   /* EQ_MP */
  [0x15] = {"Hhh", PLAIN, {0}},                   /* MP */
  [0x16] = {"Hh", PLAIN, {0}},                    /* SYM */
  [0x17] = {"Hhh", PLAIN, {0}},                   /* TRANS */
  [0x18] = {"Hhh", PLAIN, {AND}},                 /* CONJ */
  [0x19] = {"Hh", PLAIN, {AND}},                  /* CONJUNCT1 */
  [0x1A] = {"Hh", PLAIN, {AND}},                  /* CONJUNCT2 */
  [0x1B] = {"Hmh", PLAIN, {0}},                   /* DISCH */
  [0x1C] = {"Hhm", PLAIN, {OR}},                  /* DISJ1 */
  [0x1D] = {"Hmh", PLAIN, {OR}},                  /* DISJ2 */
  [0x1E] = {"Hhhh", PLAIN, {OR}},                 /* DISJ_CASES */
  [0x1F] = {"Hh", PLAIN, {NOT, FALSITY}},         /* NOT_ELIM */
  [0x20] = {"Hh", PLAIN, {NOT, FALSITY}},         /* NOT_INTRO */
  [0x21] = {"Hmh", PLAIN, {NOT, FALSITY}},        /* CCONTR */
  [0x22] = {"Hmmh", PLAIN, {SOME}},               /* EXISTS */
  [0x23] = {"Hmhh", PLAIN, {SOME}},               /* CHOOSE */
  [0x24] = {"Hmh", PLAIN, {ALL}},                 /* GEN */
  [0x25] = {"Hmh", PLAIN, {ALL}},                 /* SPEC */
  [0x26] = {"Hmh", PLAIN, {ALL}},                 /* Specialize */
  [0x27] = {"Hh(m)", PLAIN, {ALL}},               /* GENL */
  [0x28] = {"Hh(m)", PLAIN, {0}},                 /* ABSL */
  [0x29] = {"Hhm(m)", PLAIN, {0}},                /* GEN_ABS */
  [0x30] = {"Hmh", PLAIN, {0}},                   /* ABS_THM */
  [0x31] = {"Hmh", PLAIN, {0}},                   /* AP_TERM */
  [0x32] = {"Hhm", PLAIN, {0}},                   /* AP_THM */
  [0x33] = {"Hhh", PLAIN, {0}},                   /* MK_COMB */
  [0x34] = {"Hh", PLAIN, {0}},                    /* Beta */
  [0x35] = {"Hhh", PLAIN, {0}},                   /* Mk_abs */
  [0x36] = {"Hhhh", PLAIN, {0}},                  /* Mk_comb */
  [0x37] = {"Hh", PLAIN, {0}},                    /* EQ_IMP_RULE1 */
  [0x38] = {"Hh", PLAIN, {0}},                    /* EQ_IMP_RULE2 */
  [0x39] = {"Hh(mm)", PLAIN, {0}},                /* INST */
  [0x3A] = {"Hh(tt)", PLAIN, {0}},                /* INST_TYPE */
  [0x3B] = {"Hmh(mh)", PLAIN, {0}},               /* SUBST */
  [0x3C] = {"Hhh", PLAIN, {0}},                   /* deductAntisym */
  [0x40] = {"Hhy", INTRODUCE, {"bool$TYPE_DEFINITION", SOME}}, /* DEF_TYOP */
  [0x41] = {"Hh(c)", INTRODUCE, {SOME}},          /* DEF_SPEC */
  [0x42] = {"Hh(c)", INTRODUCE, {0}},             /* DEF_SPEC_GEN */
  [0x43] = {"tt(sh)(sm)", INIT, {0}},             /* COMPUTE_INIT */
  [0x44] = {"Hm(h)", COMPUTE, {0}},               /* COMPUTE */
};

static const struct op candle_ops[256] = {
  FORMAT_OPS,
  [0x10] = {"Hm", PLAIN, {0}},                    /* REFL */
  [0x11] = {"Hhh", PLAIN, {0}},                   /* TRANS */
  [0x12] = {"Hhh", PLAIN, {0}},                   /* MK_COMB */
  [0x13] = {"Hmh", PLAIN, {0}},                   /* ABS_THM */
  [0x14] = {"Hm", PLAIN, {0}},                    /* BETA */
  [0x15] = {"Hm", PLAIN, {0}},                    /* ASSUME */
  [0x16] = {"Hhh", PLAIN, {0}},                   /* EQ_MP */
  [0x17] = {"Hhh", PLAIN, {0}},                   /* DEDUCT_ANTISYM_RULE */
  [0x18] = {"Hh(mm)", PLAIN, {0}},                /* INST */
  [0x19] = {"Hh(tt)", PLAIN, {0}},                /* INST_TYPE */
  [0x20] = {"Hh", PLAIN, {0}},                    /* SYM */
  [0x21] = {"Hhh", PLAIN, {0}},                   /* PROVE_HYP */
  [0x30] = {"Hh(c)", INTRODUCE, {0}},             /* new_specification */
  [0x31] = {"Phycc", INTRODUCE, {0}},             /* new_type_definition */
  [0x40] = {"(h)", INIT, {0}},                    /* COMPUTE_INIT */
  [0x41] = {"Hm(h)", COMPUTE, {0}},               /* COMPUTE */
};

static const struct op *ops;

struct cursor {
  const uint8_t *p, *end;
  const char *fields, *loop;
  uint64_t left;            /* list items still to come */
  uint64_t value;           /* the field's number, or its name's length */
  const uint8_t *name;
};

static bool get_varint(const uint8_t **p, const uint8_t *end, uint64_t *value)
{
  uint64_t n = 0;
  for (unsigned shift = 0; *p < end; shift += 7) {
    uint8_t b = *(*p)++;
    if (shift > 56 && b) die("number too large");
    if (shift <= 56) n |= (uint64_t)(b & 0x7f) << shift;
    if (b < 0x80) {
      *value = n;
      return true;
    }
  }
  return false;
}

static struct cursor command(const uint8_t *p, const uint8_t *end)
{
  const char *fields = ops[*p].fields;
  if (!fields) die("unknown opcode 0x%X", *p);
  return (struct cursor){.p = p + 1, .end = end, .fields = fields};
}

enum { END = 0, TRUNCATED = -1 };

/* Reads the command's next field and returns its letter, '(' for a list's
   length. */
static int next(struct cursor *c)
{
  while (*c->fields == ')') {
    if (c->left) {
      c->left--;
      c->fields = c->loop;
    } else c->fields++;
  }
  int field = *c->fields;
  if (field == END) return END;
  if (!get_varint(&c->p, c->end, &c->value)) return TRUNCATED;
  c->fields++;
  switch (field) {
  case '(':
    c->left = c->value;
    c->loop = c->fields;
    c->fields = strchr(c->fields, ')');
    break;
  case 's': case 'o': case 'k': case 'y': case 'c':
    if (c->value > (uint64_t)(c->end - c->p)) return TRUNCATED;
    c->name = c->p;
    c->p += c->value;
  }
  return field;
}

/* The end of the command at p, or NULL if the buffer ends first. */
static const uint8_t *skip(const uint8_t *p, const uint8_t *end)
{
  struct cursor c = command(p, end);
  int field;
  while ((field = next(&c)) > END) {}
  return field == END ? c.p : NULL;
}

static int used_namespace(int field)
{
  return field == 't' ? TY : field == 'm' ? TM : field == 'h' ? TH : -1;
}

/* The namespace of the ids a command produces and how many, or 0. */
static int produced(const struct op *op, int *namespace)
{
  switch (op->fields[0]) {
  case 'T': *namespace = TY; return 1;
  case 'M': *namespace = TM; return 1;
  case 'H': *namespace = TH; return 1;
  case 'P': *namespace = TH; return 2;
  default: *namespace = TY; return 0;
  }
}

/* --- Inputs -------------------------------------------------------------- */

struct block {
  uint64_t offset;
  size_t kept;              /* where its part of the file's kept list starts */
  size_t n_kept;
};

struct file {
  const char *name;
  uint64_t start, end;      /* of the commands */
  uint64_t commands;
  uint64_t bound[NAMESPACES];  /* largest id + 1 */
  VEC(struct block) blocks;
  bytes kept;               /* gaps between needed commands' offsets */
  uint32_t theorems;        /* its first shared theorem + 1 */
  bool reached;
};

/* A theorem that is saved: other files and targets refer to it. */
struct theorem {
  uint64_t id;
  uint64_t uses;
  uint32_t file;
  uint32_t next;            /* the file's next one + 1 */
  uint32_t output;          /* output id + 1 */
  bool needed;
};

/* A command needed for its effect: it introduces names or sets up COMPUTE. */
struct effect { uint64_t offset; uint32_t file; bool needed; };

struct target { const uint8_t *name; size_t len; uint32_t theorem; };

static VEC(struct file) files;
static VEC(struct theorem) theorems;
static VEC(struct effect) effects;
static VEC(uint32_t) inits;              /* effects that are COMPUTE_INITs */
static VEC(struct target) targets;
static bool save_definitions;
static VEC(uint32_t) definitions;        /* theorems to save, last first */

/* Values are indices + 1. */
static struct dict saves;                /* name -> theorem */
static struct dict types, constants;     /* name -> effect introducing it */
static struct dict identities;           /* file and id -> theorem */

/* The file being read. */
static uint32_t current;
static int input;
static bytes buffer;

static struct file *open_input(uint32_t file)
{
  struct file *f = &files.at[current = file];
  input = open(f->name, O_RDONLY);
  if (input < 0) die("%s: %s", f->name, strerror(errno));
  return f;
}

static void read_input(const struct file *f, uint64_t offset, size_t size)
{
  buffer.n = 0;
  RESERVE(&buffer, size);
  while (buffer.n < size) {
    ssize_t n = pread(input, buffer.at + buffer.n, size - buffer.n,
                      (off_t)(offset + buffer.n));
    if (n < 0 && errno == EINTR) continue;
    if (n < 0) die("%s: %s", f->name, strerror(errno));
    if (n == 0) die("%s: unexpected EOF", f->name);
    buffer.n += (size_t)n;
  }
}

static void read_block(const struct file *f, size_t b)
{
  uint64_t end = b + 1 < f->blocks.n ? f->blocks.at[b + 1].offset : f->end;
  read_input(f, f->blocks.at[b].offset, end - f->blocks.at[b].offset);
}

/* Checks the header and footer and finds the commands between them. */
static void inspect(struct file *f, const char *ruleset)
{
  struct stat st;
  if (fstat(input, &st)) die("%s: %s", f->name, strerror(errno));
  uint64_t size = (uint64_t)st.st_size;

  read_input(f, 0, size < 64 ? size : 64);
  const uint8_t *p = buffer.at, *end = p + buffer.n;
  if (buffer.n < 4 || memcmp(p, "PFT", 4)) die("%s: not a PFT file", f->name);
  p += 4;
  const char *expected[] = {VERSION, ruleset};
  const char *what[] = {"version", "ruleset"};
  for (int i = 0; i < 2; i++) {
    uint64_t len;
    if (!get_varint(&p, end, &len)) die("%s: unexpected EOF", f->name);
    size_t shown = len < (uint64_t)(end - p) ? len : (size_t)(end - p);
    if (len != strlen(expected[i]) || shown != len ||
        memcmp(p, expected[i], len))
      die("%s %.*s in %s; expected %s", what[i], (int)shown, (const char *)p,
          f->name, expected[i]);
    p += len;
  }
  f->start = (uint64_t)(p - buffer.at);

  read_input(f, size - 2, 2);
  uint64_t len = buffer.at[0] + 256u * buffer.at[1];
  if (len == 0 || len + 2 > size) die("%s: bad footer length", f->name);
  f->end = size - 2 - len;
  read_input(f, f->end, len);
  p = buffer.at, end = p + len;
  if (*p++ != 0xFF) die("%s: bad footer opcode", f->name);
  for (int i = 0; i < NAMESPACES; i++) {
    uint64_t bound;
    if (!get_varint(&p, end, &bound)) die("%s: truncated footer", f->name);
  }
}

/* --- Index --------------------------------------------------------------- */

static union value *identity(uint64_t id, bool add)
{
  uint64_t key[2] = {current, id};
  return add ? insert(&identities, key, sizeof key)
             : find(&identities, key, sizeof key);
}

static uint32_t shared_theorem(uint64_t id)
{
  union value *known = identity(id, true);
  if (!known->n) {
    if (theorems.n >= INT32_MAX) die("too many saved theorems");
    PUSH(&theorems, (struct theorem){.id = id, .file = current,
                                     .next = files.at[current].theorems});
    known->n = files.at[current].theorems = (uint32_t)theorems.n;
  }
  return (uint32_t)known->n - 1;
}

static void index_command(struct file *f, uint64_t offset, const uint8_t *p,
                          const uint8_t *end)
{
  const struct op *op = &ops[*p];
  struct cursor c = command(p, end);
  int namespace, count = produced(op, &namespace);
  uint64_t id = 0;

  f->commands++;
  if (count) {
    next(&c);
    id = c.value;
    if (id + (uint64_t)count > f->bound[namespace])
      f->bound[namespace] = id + (uint64_t)count;
  }
  switch (op->kind) {
  case SAVE: {
    next(&c);
    const uint8_t *name = c.name;
    size_t len = c.value;
    next(&c);
    uint32_t theorem = shared_theorem(c.value);
    insert(&saves, name, len)->n = theorem + 1;
    break;
  }
  case LOAD: {
    next(&c);
    const union value *saved = find(&saves, c.name, c.value);
    if (saved) identity(id, true)->n = saved->n;
    break;
  }
  case INIT:
    PUSH(&inits, (uint32_t)effects.n);
    PUSH(&effects, (struct effect){.offset = offset, .file = current});
    break;
  case INTRODUCE:
    PUSH(&effects, (struct effect){.offset = offset, .file = current});
    for (int field; (field = next(&c)) != END;)
      if (field == 'y' || field == 'c')
        insert(field == 'y' ? &types : &constants, c.name, c.value)->n =
          effects.n;
    break;
  default:
    break;
  }
}

static void index_file(struct file *f)
{
  size_t want = BLOCK;
  for (uint64_t offset = f->start; offset < f->end;) {
    size_t size = f->end - offset < want ? f->end - offset : want;
    read_input(f, offset, size);
    const uint8_t *p = buffer.at, *end = p + size, *after;
    for (; p < end && (after = skip(p, end)); p = after)
      index_command(f, offset + (uint64_t)(p - buffer.at), p, after);
    if (p == buffer.at) {
      if (size == f->end - offset) die("%s: unexpected EOF", f->name);
      want *= 2;
      continue;
    }
    PUSH(&f->blocks, (struct block){.offset = offset});
    offset += (uint64_t)(p - buffer.at);
    want = BLOCK;
  }
}

/* --- One file's ids ------------------------------------------------------ */

/* Dense for ordinary ids; ids far above the command count are hashed. */
static struct { struct slot *dense; uint64_t n; struct dict sparse; }
  ids[NAMESPACES];

static void open_ids(const struct file *f)
{
  for (int ns = 0; ns < NAMESPACES; ns++) {
    uint64_t limit = 1024 + 2 * f->commands;
    ids[ns].n = f->bound[ns] < limit ? f->bound[ns] : limit;
    ids[ns].dense = zeroed(ids[ns].n, sizeof *ids[ns].dense);
  }
}

static void close_ids(void)
{
  for (int ns = 0; ns < NAMESPACES; ns++) {
    free(ids[ns].dense);
    clear(&ids[ns].sparse);
  }
}

/* Valid until the next call. */
static struct slot *id_slot(int ns, uint64_t id)
{
  return id < ids[ns].n ? &ids[ns].dense[id]
                        : &insert(&ids[ns].sparse, &id, sizeof id)->slot;
}

static void add_use(struct slot *s)
{
  if (++s->uses == 0) die("too many uses of one id");
}

/* --- Reach --------------------------------------------------------------- */

static uint64_t unproduced;   /* marked ids whose producer is still to come */

static void mark(struct slot *s)
{
  if (!s->tag) unproduced++;
  s->tag = 1;
}

static void need_effect(uint32_t e)
{
  effects.at[e].needed = true;
  files.at[effects.at[e].file].reached = true;
}

static bool precedes(const struct effect *e, uint64_t offset)
{
  return e->file < current || (e->file == current && e->offset < offset);
}

/* Names no input introduces are supplied by the replay environment. */
static void need_name(const struct dict *names, const void *name, size_t len,
                      uint64_t offset)
{
  const union value *known = find(names, name, len);
  if (!known) return;
  uint32_t e = (uint32_t)known->n - 1;
  if (!precedes(&effects.at[e], offset))
    die("name used before introduction: %.*s; inputs must be in dependency "
        "order", (int)len, (const char *)name);
  need_effect(e);
}

static void need_theorem(uint32_t theorem)
{
  theorems.at[theorem].needed = true;
  files.at[theorems.at[theorem].file].reached = true;
}

static void reach_load(uint64_t id, const struct cursor *c)
{
  const union value *source = identity(id, false);
  uint32_t theorem = source ? (uint32_t)source->n - 1 : 0;
  if (!source || (theorems.at[theorem].file == current &&
                  theorems.at[theorem].id == id)) {
    const char *why = find(&saves, c->name, c->value) ?
      "LOAD before SAVE: %.*s; inputs must be in dependency order" :
      "unknown LOAD: %.*s";
    die(why, (int)c->value, (const char *)c->name);
  }
  need_theorem(theorem);
  theorems.at[theorem].uses += id_slot(TH, id)->uses;
  if (theorems.at[theorem].file == current)
    mark(id_slot(TH, theorems.at[theorem].id));
}

static void reach_command(uint64_t offset, const uint8_t *p,
                          const uint8_t *end)
{
  const struct op *op = &ops[*p];
  struct cursor c = command(p, end);
  int namespace, count = produced(op, &namespace);
  if (count) next(&c);
  uint64_t id = c.value;

  if (op->kind == LOAD) {
    next(&c);
    reach_load(id, &c);
    return;
  }
  if (op->kind == INTRODUCE && save_definitions)
    for (int i = count; i-- > 0;) {
      uint32_t theorem = shared_theorem(id + (uint64_t)i);
      theorems.at[theorem].uses++;
      PUSH(&definitions, theorem);
    }
  if (op->kind == COMPUTE) {
    size_t i = inits.n;
    while (i > 0 && !precedes(&effects.at[inits.at[i - 1]], offset)) i--;
    if (i == 0) die("COMPUTE before COMPUTE_INIT");
    need_effect(inits.at[i - 1]);
  }
  for (int i = 0; i < 2 && op->needs[i]; i++)
    need_name(&constants, op->needs[i], strlen(op->needs[i]), offset);
  for (int field; (field = next(&c)) != END;) {
    int ns = used_namespace(field);
    if (ns >= 0) {
      struct slot *s = id_slot(ns, c.value);
      mark(s);
      add_use(s);
    } else if (field == 'o' || field == 'k') {
      need_name(field == 'o' ? &types : &constants, c.name, c.value, offset);
    }
  }
}

/* Whether an id the command produces is needed; clears the marks. */
static bool take_marks(const uint8_t *p, const uint8_t *end)
{
  int namespace, count = produced(&ops[*p], &namespace);
  if (!count) return false;
  struct cursor c = command(p, end);
  next(&c);
  bool needed = false;
  for (int i = 0; i < count; i++) {
    struct slot *s = id_slot(namespace, c.value + (uint64_t)i);
    if (!s->tag) continue;
    needed = true;
    s->tag = 0;
    unproduced--;
  }
  return needed;
}

/* Commands only use what earlier ones made, so one backward walk finds every
   needed command. */
static void reach_file(uint32_t file)
{
  static VEC(size_t) starts;
  static size_t e;            /* effects before this one are still ahead */
  static bool begun;
  if (!begun) e = effects.n, begun = true;

  struct file *f = open_input(file);
  open_ids(f);
  unproduced = 0;
  for (uint32_t t = f->theorems; t; t = theorems.at[t - 1].next)
    if (theorems.at[t - 1].needed) mark(id_slot(TH, theorems.at[t - 1].id));

  for (size_t b = f->blocks.n; b-- > 0;) {
    struct block *block = &f->blocks.at[b];
    read_block(f, b);
    const uint8_t *end = buffer.at + buffer.n;
    starts.n = 0;
    for (const uint8_t *p = buffer.at; p < end; p = skip(p, end))
      PUSH(&starts, (size_t)(p - buffer.at));

    size_t kept = starts.n;   /* needed ones are moved up from here */
    for (size_t i = starts.n; i-- > 0;) {
      const uint8_t *p = buffer.at + starts.at[i];
      uint64_t offset = block->offset + starts.at[i];
      while (e > 0 && !precedes(&effects.at[e - 1], offset + 1)) e--;
      const struct effect *effect = e > 0 ? &effects.at[e - 1] : NULL;
      bool needed = take_marks(p, end);
      if (effect && effect->file == file && effect->offset == offset)
        needed |= effect->needed;
      if (!needed) continue;
      reach_command(offset, p, end);
      starts.at[--kept] = starts.at[i];
    }
    block->kept = f->kept.n;
    block->n_kept = starts.n - kept;
    for (size_t last = 0; kept < starts.n; last = starts.at[kept++])
      put_varint(&f->kept, starts.at[kept] - last);
  }
  if (unproduced)
    die("%s: a needed command uses an id that nothing before it produces",
        f->name);
  for (uint32_t t = f->theorems; t; t = theorems.at[t - 1].next)
    theorems.at[t - 1].uses += id_slot(TH, theorems.at[t - 1].id)->uses;
  close_ids();
  close(input);
}

/* --- Output ids ---------------------------------------------------------- */

/* Free ids below `next` as a bitmap; bit i of level[l + 1] says word i of
   level[l] is not zero. */
enum { LEVELS = 5, MAX_IDS = 1 << 6 * LEVELS };

static struct { uint64_t *level[LEVELS]; uint32_t next; } pool[NAMESPACES];

static void open_pools(void)
{
  for (int ns = 0; ns < NAMESPACES; ns++)
    for (int l = 0; l < LEVELS; l++)
      pool[ns].level[l] =
        zeroed(((size_t)MAX_IDS >> 6 * (l + 1)) + 1, sizeof(uint64_t));
}

static uint32_t lowest_bit(uint64_t word)
{
  uint32_t low = (uint32_t)word;
  return (uint32_t)(low ? ffs((int)low) : 32 + ffs((int)(word >> 32))) - 1;
}

static uint32_t fresh_ids(int ns, uint32_t n)
{
  uint32_t id = pool[ns].next;
  if (id > MAX_IDS - n) die("too many live ids");
  pool[ns].next += n;
  return id;
}

static void free_id(int ns, uint32_t id)
{
  for (int l = 0; l < LEVELS; l++, id >>= 6) {
    uint64_t *word = &pool[ns].level[l][id >> 6], old = *word;
    *word |= UINT64_C(1) << (id & 63);
    if (old) break;
  }
}

static void take_id(int ns, uint32_t id)
{
  for (int l = 0; l < LEVELS; l++, id >>= 6) {
    uint64_t *word = &pool[ns].level[l][id >> 6];
    *word &= ~(UINT64_C(1) << (id & 63));
    if (*word) break;
  }
}

static uint32_t new_id(int ns)
{
  if (!pool[ns].level[LEVELS - 1][0]) return fresh_ids(ns, 1);
  uint32_t id = 0;
  for (int l = LEVELS; l-- > 0;)
    id = id << 6 | lowest_bit(pool[ns].level[l][id]);
  take_id(ns, id);
  return id;
}

/* The first of two consecutive ids. */
static uint32_t new_id_pair(int ns)
{
  const uint64_t *free_ids = pool[ns].level[0];
  for (uint32_t w = 0; w <= pool[ns].next >> 6; w++) {
    uint64_t pairs = free_ids[w] & (free_ids[w] >> 1 | free_ids[w + 1] << 63);
    if (!pairs) continue;
    uint32_t id = w << 6 | lowest_bit(pairs);
    take_id(ns, id);
    take_id(ns, id + 1);
    return id;
  }
  return fresh_ids(ns, 2);
}

/* --- Emit ---------------------------------------------------------------- */

#define SHARED (UINT32_C(1) << 31)   /* the tag's other bits: a theorem */

static int output;
static const char *output_name;
static bytes out;

static void flush(void)
{
  for (size_t done = 0; done < out.n;) {
    ssize_t n = write(output, out.at + done, out.n - done);
    if (n < 0 && errno != EINTR) die("%s: %s", output_name, strerror(errno));
    if (n > 0) done += (size_t)n;
  }
  out.n = 0;
}

static uint32_t output_id(const struct slot *s)
{
  uint32_t id = s->tag & SHARED ? theorems.at[s->tag & ~SHARED].output
                                : s->tag;
  if (!id) die("input ids must not be reused");
  return id - 1;
}

static void delete_id(int ns, uint32_t id)
{
  PUSH(&out, (uint8_t)(0xE0 + ns));
  put_varint(&out, id);
  free_id(ns, id);
}

static void drop_theorem(struct theorem *t)
{
  if (--t->uses) return;
  delete_id(TH, t->output - 1);
  t->output = 0;
}

static void drop_use(int ns, struct slot *s)
{
  if (s->tag & SHARED) {
    drop_theorem(&theorems.at[s->tag & ~SHARED]);
  } else if (--s->uses == 0) {
    delete_id(ns, s->tag - 1);
    s->tag = 0;
  }
}

static void count_uses(const uint8_t *p, const uint8_t *end)
{
  struct cursor c = command(p, end);
  if (ops[*p].kind == LOAD) {
    next(&c);
    uint32_t theorem = (uint32_t)identity(c.value, false)->n - 1;
    id_slot(TH, c.value)->tag = SHARED | theorem;
    return;
  }
  for (int field; (field = next(&c)) != END;) {
    int ns = used_namespace(field);
    if (ns < 0) continue;
    struct slot *s = id_slot(ns, c.value);
    if (!(s->tag & SHARED)) add_use(s);
  }
}

static void emit_command(const uint8_t *p, const uint8_t *end)
{
  if (ops[*p].kind == LOAD) return;
  int namespace, count = produced(&ops[*p], &namespace);
  struct cursor c = command(p, end);
  uint64_t id = 0;

  PUSH(&out, *p);
  if (count) {
    next(&c);
    id = c.value;
    uint32_t new = count == 2 ? new_id_pair(namespace) : new_id(namespace);
    put_varint(&out, new);
    for (uint32_t i = 0; i < (uint32_t)count; i++) {
      struct slot *s = id_slot(namespace, id + i);
      if (s->tag & SHARED) theorems.at[s->tag & ~SHARED].output = new + i + 1;
      else s->tag = new + i + 1;
    }
  }
  const struct cursor operands = c;
  for (int field; (field = next(&c)) != END;) {
    int ns = used_namespace(field);
    put_varint(&out, ns < 0 ? c.value : output_id(id_slot(ns, c.value)));
    if (islower(field) && ns < 0 && field != 'v')
      put_bytes(&out, c.name, c.value);
  }

  c = operands;
  for (int field; (field = next(&c)) != END;) {
    int ns = used_namespace(field);
    if (ns >= 0) drop_use(ns, id_slot(ns, c.value));
  }
  for (int i = 0; i < count; i++) {
    struct slot *s = id_slot(namespace, id + (uint64_t)i);
    if (s->tag & SHARED || s->uses) continue;
    delete_id(namespace, s->tag - 1);
    s->tag = 0;
  }
  if (out.n >= BLOCK) flush();
}

static void each_kept(const struct file *f,
                      void (*visit)(const uint8_t *, const uint8_t *))
{
  for (size_t b = 0; b < f->blocks.n; b++) {
    const struct block *block = &f->blocks.at[b];
    if (!block->n_kept) continue;
    read_block(f, b);
    const uint8_t *gap = f->kept.at + block->kept;
    const uint8_t *gaps_end = f->kept.at + f->kept.n;
    const uint8_t *p = buffer.at;
    for (size_t i = 0; i < block->n_kept; i++) {
      uint64_t distance = 0;
      get_varint(&gap, gaps_end, &distance);
      p += distance;
      visit(p, buffer.at + buffer.n);
    }
  }
}

static void emit_file(uint32_t file)
{
  struct file *f = open_input(file);
  open_ids(f);
  for (uint32_t t = f->theorems; t; t = theorems.at[t - 1].next)
    if (theorems.at[t - 1].uses)
      id_slot(TH, theorems.at[t - 1].id)->tag = SHARED | (t - 1);
  each_kept(f, count_uses);
  each_kept(f, emit_command);
  close_ids();
  FREE(&f->blocks);
  FREE(&f->kept);
  close(input);
}

static void save_theorem(const void *name, size_t len, struct theorem *t)
{
  PUSH(&out, 0x50);
  put_name(&out, name, len);
  put_varint(&out, t->output - 1);
  drop_theorem(t);
}

static void emit(const char *ruleset)
{
  open_pools();
  put_bytes(&out, "PFT", 4);
  put_name(&out, VERSION, strlen(VERSION));
  put_name(&out, ruleset, strlen(ruleset));
  for (uint32_t file = 0; file < files.n; file++)
    if (files.at[file].reached) emit_file(file);

  for (size_t i = 0; i < targets.n; i++)
    save_theorem(targets.at[i].name, targets.at[i].len,
                 &theorems.at[targets.at[i].theorem]);
  for (size_t i = definitions.n; i-- > 0;) {
    struct theorem *t = &theorems.at[definitions.at[i]];
    char name[32];
    int len = snprintf(name, sizeof name, "def:%" PRIu32, t->output - 1);
    save_theorem(name, (size_t)len, t);
  }

  size_t footer = out.n;
  PUSH(&out, 0xFF);
  for (int ns = 0; ns < NAMESPACES; ns++) put_varint(&out, pool[ns].next);
  size_t len = out.n - footer;
  PUSH(&out, (uint8_t)len);
  PUSH(&out, (uint8_t)(len >> 8));
  flush();
}

/* --- Targets ------------------------------------------------------------- */

static void add_target(const void *name, size_t len, uint64_t theorem)
{
  PUSH(&targets, (struct target){name, len, (uint32_t)theorem - 1});
}

static void add_named(const char *name)
{
  const union value *saved = find(&saves, name, strlen(name));
  if (!saved) die("target not found: %s", name);
  add_target(name, strlen(name), saved->n);
}

static int by_name(const void *a, const void *b)
{
  const struct target *x = a, *y = b;
  int order = memcmp(x->name, y->name, x->len < y->len ? x->len : y->len);
  return order ? order : (x->len > y->len) - (x->len < y->len);
}

static void add_theory(const char *theory)
{
  size_t len = strlen(theory), first = targets.n;
  for (size_t i = 0; i < saves.entries.n; i++) {
    const struct entry *e = &saves.entries.at[i];
    const uint8_t *name = saves.keys.at + e->key;
    if (e->len > len && !memcmp(name, theory, len) && name[len] == '$')
      add_target(name, e->len, e->value.n);
  }
  if (targets.n == first) die("no exports for theory %s", theory);
  qsort(targets.at + first, targets.n - first, sizeof *targets.at, by_name);
}

/* --- Command line -------------------------------------------------------- */

static void add_input(const char *name)
{
  PUSH(&files, (struct file){.name = name});
}

/* Adds the paths an order file lists, relative to its own directory. */
static void read_order(const char *order)
{
  FILE *in = fopen(order, "r");
  if (!in) die("%s: %s", order, strerror(errno));
  const char *slash = strrchr(order, '/');
  int dir = slash ? (int)(slash - order) + 1 : 0;
  char *line = NULL;
  size_t cap = 0;
  while (getline(&line, &cap, in) >= 0) {
    char *path = line;
    while (isspace((unsigned char)*path)) path++;
    size_t len = strlen(path);
    while (len && isspace((unsigned char)path[len - 1])) path[--len] = 0;
    if (!len) continue;
    int prefix = *path == '/' ? 0 : dir;
    char *name = zeroed((size_t)prefix + len + 1, 1);
    memcpy(name, order, (size_t)prefix);
    memcpy(name + prefix, path, len);
    add_input(name);
  }
  if (ferror(in)) die("%s: %s", order, strerror(errno));
  free(line);
  fclose(in);
}

static void check_output(void)
{
  struct stat to, from;
  if (stat(output_name, &to)) return;
  for (size_t i = 0; i < files.n; i++)
    if (!stat(files.at[i].name, &from) && from.st_dev == to.st_dev &&
        from.st_ino == to.st_ino)
      die("output is an input file: %s", files.at[i].name);
}

int main(int argc, char **argv)
{
  VEC(const char *) names = {0}, theories = {0};
  const char *ruleset = NULL;

  for (int i = 1; i < argc; i++) {
    const char *option = argv[i];
    if (!strcmp(option, "--save-defs")) {
      save_definitions = true;
      continue;
    }
    const char *value = argv[++i];
    if (!value) die("unknown or incomplete option %s", option);
    if (!strcmp(option, "--ruleset")) ruleset = value;
    else if (!strcmp(option, "--output")) output_name = value;
    else if (!strcmp(option, "--input")) add_input(value);
    else if (!strcmp(option, "--order")) read_order(value);
    else if (!strcmp(option, "--target")) PUSH(&names, value);
    else if (!strcmp(option, "--all")) PUSH(&theories, value);
    else die("unknown or incomplete option %s", option);
  }
  if (!ruleset) die("missing --ruleset");
  if (!strcmp(ruleset, "hol4")) ops = hol4_ops;
  else if (!strcmp(ruleset, "candle")) ops = candle_ops;
  else die("unsupported ruleset %s; expected hol4|candle", ruleset);
  if (!output_name) die("missing --output");
  if (!files.n) die("no input files");
  if (!names.n && !theories.n) die("no targets");
  for (size_t i = 0; i < names.n; i++) {
    const char *dollar = strchr(names.at[i], '$');
    if (!dollar || dollar == names.at[i] || !dollar[1])
      die("invalid --target %s; expected THEORY$THEOREM", names.at[i]);
  }
  check_output();

  for (uint32_t file = 0; file < files.n; file++) {
    struct file *f = open_input(file);
    inspect(f, ruleset);
    index_file(f);
    close(input);
  }
  for (size_t i = 0; i < names.n; i++) add_named(names.at[i]);
  for (size_t i = 0; i < theories.n; i++) add_theory(theories.at[i]);
  for (size_t i = 0; i < targets.n; i++) {
    need_theorem(targets.at[i].theorem);
    theorems.at[targets.at[i].theorem].uses++;
  }
  for (uint32_t file = (uint32_t)files.n; file-- > 0;)
    if (files.at[file].reached) reach_file(file);

  output = open(output_name, O_WRONLY | O_CREAT | O_TRUNC, 0666);
  if (output < 0) die("%s: %s", output_name, strerror(errno));
  emit(ruleset);
  if (close(output)) die("%s: %s", output_name, strerror(errno));
  return EXIT_SUCCESS;
}
