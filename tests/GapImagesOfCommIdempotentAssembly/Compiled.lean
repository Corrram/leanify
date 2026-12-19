import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommIdempotentAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommIdempotentAssembly/article.tex --lean tests/GapImagesOfCommIdempotentAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommIdempotentAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommIdempotentAssembly "article.tex" "fnv1a64:930ba05a2fa9f2f5" with GapImagesOfCommIdempotentAssembly.vocabulary
