import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddExtensionEquivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddExtensionEquivalence/article.tex --lean tests/GapImagesOfAddExtensionEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddExtensionEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddExtensionEquivalence "article.tex" "fnv1a64:e7eb94ecf451dceb" with GapImagesOfAddExtensionEquivalence.vocabulary
