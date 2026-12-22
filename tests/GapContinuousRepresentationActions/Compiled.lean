import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Continuous linear actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousRepresentationActions/article.tex --lean tests/GapContinuousRepresentationActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousRepresentationActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousRepresentationActions "article.tex" "fnv1a64:2e25f014fac2298b" with GapContinuousRepresentationActions.vocabulary
