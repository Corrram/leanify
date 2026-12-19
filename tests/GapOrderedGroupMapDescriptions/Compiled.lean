import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered group maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedGroupMapDescriptions/article.tex --lean tests/GapOrderedGroupMapDescriptions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedGroupMapDescriptions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedGroupMapDescriptions "article.tex" "fnv1a64:8f2db3273fa80e64" with GapOrderedGroupMapDescriptions.vocabulary
