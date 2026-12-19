import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Vertical composition of representatives in a free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryVerticalComposites/article.tex --lean tests/GapFreeBicategoryVerticalComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryVerticalComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryVerticalComposites "article.tex" "fnv1a64:a8cd04f32c99b386" with GapFreeBicategoryVerticalComposites.vocabulary
