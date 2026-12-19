import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A section and its retraction.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionRetractionIdentities/article.tex --lean tests/GapSectionRetractionIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionRetractionIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionRetractionIdentities "article.tex" "fnv1a64:8cb19d4f5aecd749" with GapSectionRetractionIdentities.vocabulary
