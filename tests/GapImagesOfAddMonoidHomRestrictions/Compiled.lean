import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddMonoidHomRestrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddMonoidHomRestrictions/article.tex --lean tests/GapImagesOfAddMonoidHomRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddMonoidHomRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddMonoidHomRestrictions "article.tex" "fnv1a64:40d24af486c941b7" with GapImagesOfAddMonoidHomRestrictions.vocabulary
