import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCongruenceAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCongruenceAssembly/article.tex --lean tests/GapImagesOfCongruenceAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCongruenceAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCongruenceAssembly "article.tex" "fnv1a64:e16c20d87683b750" with GapImagesOfCongruenceAssembly.vocabulary
