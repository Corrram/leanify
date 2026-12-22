import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling an enriched category.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledEnrichedObjectTypes/article.tex --lean tests/GapBundledEnrichedObjectTypes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledEnrichedObjectTypes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledEnrichedObjectTypes "article.tex" "fnv1a64:4177af23d13d8fe2" with GapBundledEnrichedObjectTypes.vocabulary
