import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms of groups with zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroGroupMorphisms/article.tex --lean tests/GapZeroGroupMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroGroupMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroGroupMorphisms "article.tex" "fnv1a64:24d914e401b7817b" with GapZeroGroupMorphisms.vocabulary
