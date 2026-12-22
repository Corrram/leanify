import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfExtensionEquivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfExtensionEquivalence/article.tex --lean tests/GapImagesOfExtensionEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfExtensionEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfExtensionEquivalence "article.tex" "fnv1a64:aef20e49323065bb" with GapImagesOfExtensionEquivalence.vocabulary
