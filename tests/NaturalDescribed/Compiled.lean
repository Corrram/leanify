import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of what a text says with `the` object of a kind (`$x$ is the integer with $2x=4$.`), with a
clause behind a new object (`Set $y\coloneqq x+1$, which is negative.`), with two descriptions of a
class (`the class of even integers, that is, integers divisible by $2$`), with the product of two
ideals and with a formula of numerals alone in a ring. The last section has wordings that readers
take in two ways: each has a finding that names the edit. The article has an example of each row of
docs/writing.md on these wordings. After editing the article, run

    lake exe leanify prepare tests/NaturalDescribed/article.tex --lean tests/NaturalDescribed/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and three fields. -/
def NaturalDescribed.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "numbers", "realsets"]

#leanify_article NaturalDescribed "article.tex" "fnv1a64:ad66437ceeb0d6e5" with NaturalDescribed.vocabulary
