import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAbsoluteValueConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAbsoluteValueConstruction/article.tex --lean tests/GapImagesOfAbsoluteValueConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAbsoluteValueConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAbsoluteValueConstruction "article.tex" "fnv1a64:fef9db72ac36d06e" with GapImagesOfAbsoluteValueConstruction.vocabulary
