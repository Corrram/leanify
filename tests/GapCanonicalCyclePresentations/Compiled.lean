import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical presentations of cycles and opcycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalCyclePresentations/article.tex --lean tests/GapCanonicalCyclePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalCyclePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalCyclePresentations "article.tex" "fnv1a64:3e82ba56d9750b00" with GapCanonicalCyclePresentations.vocabulary
