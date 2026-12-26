signature wordspp =
sig

  val words_printer : term_grammar.userprinter
  val words_cast_printer : term_grammar.userprinter

  val printing       : HOLFlags.flag
  val cast_printing  : HOLFlags.bflag
  val pp_as_2s_comp  : HOLFlags.bflag
  val oversized_literals : HOLFlags.flag

  val install_length_guesser : (Term.term -> Term.term) -> unit

end
