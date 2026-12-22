import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the comparison at the image point.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointImageSheafNaturality/article.tex --lean tests/GapSitePointImageSheafNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointImageSheafNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointImageSheafNaturality "article.tex" "fnv1a64:fd21166acf0e0723" with GapSitePointImageSheafNaturality.vocabulary
