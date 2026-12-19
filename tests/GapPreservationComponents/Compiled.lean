import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of preservation isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservationComponents/article.tex --lean tests/GapPreservationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservationComponents "article.tex" "fnv1a64:3faaa1e5a32f8e7f" with GapPreservationComponents.vocabulary
