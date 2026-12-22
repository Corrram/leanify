import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfChainHomotopyAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfChainHomotopyAssembly/article.tex --lean tests/GapImagesOfChainHomotopyAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfChainHomotopyAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfChainHomotopyAssembly "article.tex" "fnv1a64:49a4fba6192ee6fe" with GapImagesOfChainHomotopyAssembly.vocabulary
