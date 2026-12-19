import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Completing the real numbers.
Regenerate the pin with

    lake exe leanify prepare tests/GapCauchyCompletions/article.tex --lean tests/GapCauchyCompletions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCauchyCompletions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCauchyCompletions "article.tex" "fnv1a64:c71753cac9145d2f" with GapCauchyCompletions.vocabulary
