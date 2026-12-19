import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cusp forms of level one.
Regenerate the pin with

    lake exe leanify prepare tests/GapCuspFormPresentations/article.tex --lean tests/GapCuspFormPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCuspFormPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCuspFormPresentations "article.tex" "fnv1a64:e2d2c1f2670d9f99" with GapCuspFormPresentations.vocabulary
