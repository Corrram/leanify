import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms in a full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullObjects/article.tex --lean tests/GapFullObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullObjects "article.tex" "fnv1a64:fec5b9b6f6fde7f2" with GapFullObjects.vocabulary
