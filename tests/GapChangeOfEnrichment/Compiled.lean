import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects under changes of enrichment.
Regenerate the pin with

    lake exe leanify prepare tests/GapChangeOfEnrichment/article.tex --lean tests/GapChangeOfEnrichment/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChangeOfEnrichment.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChangeOfEnrichment "article.tex" "fnv1a64:4d4e654c6205b344" with GapChangeOfEnrichment.vocabulary
