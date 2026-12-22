import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of a refinement out of a disjoint union of covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverSumLiftValues/article.tex --lean tests/GapPrecoverSumLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverSumLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverSumLiftValues "article.tex" "fnv1a64:1dd44922da1e91c9" with GapPrecoverSumLiftValues.vocabulary
