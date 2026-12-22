import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfScalarRoundAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfScalarRoundAssembly/article.tex --lean tests/GapImagesOfScalarRoundAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfScalarRoundAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfScalarRoundAssembly "article.tex" "fnv1a64:575c1bf75abf147e" with GapImagesOfScalarRoundAssembly.vocabulary
