import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a presheaf from its value at a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousPresheafSections/article.tex --lean tests/GapContinuousPresheafSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousPresheafSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousPresheafSections "article.tex" "fnv1a64:0dd456479ae5d030" with GapContinuousPresheafSections.vocabulary
