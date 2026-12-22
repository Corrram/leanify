import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfBialgebraCounitAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfBialgebraCounitAssembly/article.tex --lean tests/GapImagesOfBialgebraCounitAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfBialgebraCounitAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfBialgebraCounitAssembly "article.tex" "fnv1a64:28eb8411af02b425" with GapImagesOfBialgebraCounitAssembly.vocabulary
