import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfHahnAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfHahnAssembly/article.tex --lean tests/GapImagesOfHahnAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfHahnAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfHahnAssembly "article.tex" "fnv1a64:8fa804b85ebe33b8" with GapImagesOfHahnAssembly.vocabulary
