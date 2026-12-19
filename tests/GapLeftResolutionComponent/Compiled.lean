import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The commuting triangle for a morphism of left resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftResolutionComponent/article.tex --lean tests/GapLeftResolutionComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftResolutionComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftResolutionComponent "article.tex" "fnv1a64:1b0b91edf923c19c" with GapLeftResolutionComponent.vocabulary
