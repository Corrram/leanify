import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying counit of the bimonoid comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimonoidCounitUnderlyingValues/article.tex --lean tests/GapBimonoidCounitUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimonoidCounitUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimonoidCounitUnderlyingValues "article.tex" "fnv1a64:8f956f1920126ac6" with GapBimonoidCounitUnderlyingValues.vocabulary
