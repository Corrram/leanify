import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction of a polynomial quotient modulo an ideal.
Regenerate the pin with

    lake exe leanify prepare tests/GapRootIdealQuotients/article.tex --lean tests/GapRootIdealQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRootIdealQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRootIdealQuotients "article.tex" "fnv1a64:cae9100699bce881" with GapRootIdealQuotients.vocabulary
