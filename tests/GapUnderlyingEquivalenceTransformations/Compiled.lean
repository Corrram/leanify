import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting to the natural transformation between equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingEquivalenceTransformations/article.tex --lean tests/GapUnderlyingEquivalenceTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingEquivalenceTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingEquivalenceTransformations "article.tex" "fnv1a64:0b4db58aefd96ec8" with GapUnderlyingEquivalenceTransformations.vocabulary
