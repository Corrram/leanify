import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting arrows to the full subcategory of all objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalSubcategoryArrowTransport/article.tex --lean tests/GapUniversalSubcategoryArrowTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalSubcategoryArrowTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalSubcategoryArrowTransport "article.tex" "fnv1a64:2bd69aa3e6fe07a9" with GapUniversalSubcategoryArrowTransport.vocabulary
