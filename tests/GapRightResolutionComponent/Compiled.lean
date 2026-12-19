import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The commuting triangle for a morphism of right resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightResolutionComponent/article.tex --lean tests/GapRightResolutionComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightResolutionComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightResolutionComponent "article.tex" "fnv1a64:6ed64b46a10b28b6" with GapRightResolutionComponent.vocabulary
