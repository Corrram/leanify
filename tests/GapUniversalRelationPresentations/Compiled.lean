import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Effectivity of an internal relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalRelationPresentations/article.tex --lean tests/GapUniversalRelationPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalRelationPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalRelationPresentations "article.tex" "fnv1a64:639d2a12a9a542b0" with GapUniversalRelationPresentations.vocabulary
