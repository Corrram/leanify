import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced topology comparison for dense functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverDenseInducedSheafEquivalenceValues/article.tex --lean tests/GapCoverDenseInducedSheafEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverDenseInducedSheafEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverDenseInducedSheafEquivalenceValues "article.tex" "fnv1a64:14f548257b188104" with GapCoverDenseInducedSheafEquivalenceValues.vocabulary
