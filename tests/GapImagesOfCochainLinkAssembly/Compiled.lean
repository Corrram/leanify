import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCochainLinkAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCochainLinkAssembly/article.tex --lean tests/GapImagesOfCochainLinkAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCochainLinkAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCochainLinkAssembly "article.tex" "fnv1a64:ba73e109e99859a4" with GapImagesOfCochainLinkAssembly.vocabulary
