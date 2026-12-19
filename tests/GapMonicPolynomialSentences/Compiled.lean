import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monic polynomial sentences.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonicPolynomialSentences/article.tex --lean tests/GapMonicPolynomialSentences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonicPolynomialSentences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonicPolynomialSentences "article.tex" "fnv1a64:05204c32990b2371" with GapMonicPolynomialSentences.vocabulary
