import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfBialgebraAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfBialgebraAssembly/article.tex --lean tests/GapImagesOfBialgebraAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfBialgebraAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfBialgebraAssembly "article.tex" "fnv1a64:123c432de4cf144e" with GapImagesOfBialgebraAssembly.vocabulary
