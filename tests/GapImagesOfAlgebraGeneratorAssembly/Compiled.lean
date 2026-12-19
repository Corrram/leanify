import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAlgebraGeneratorAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAlgebraGeneratorAssembly/article.tex --lean tests/GapImagesOfAlgebraGeneratorAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAlgebraGeneratorAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAlgebraGeneratorAssembly "article.tex" "fnv1a64:18b95f2c99ac1480" with GapImagesOfAlgebraGeneratorAssembly.vocabulary
