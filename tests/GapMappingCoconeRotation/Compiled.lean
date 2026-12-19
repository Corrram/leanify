import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rotating the mapping cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappingCoconeRotation/article.tex --lean tests/GapMappingCoconeRotation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappingCoconeRotation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappingCoconeRotation "article.tex" "fnv1a64:1970d071ac41f860" with GapMappingCoconeRotation.vocabulary
