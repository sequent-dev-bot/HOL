load "Consumer";
val _ = if Consumer.answer = 42 then () else raise Fail "wrong library";
