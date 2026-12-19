import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Logarithmic embeddings of units.
Regenerate the pin with

    lake exe leanify prepare tests/GapLogarithmicUnitSums/article.tex --lean tests/GapLogarithmicUnitSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLogarithmicUnitSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLogarithmicUnitSums "article.tex" "fnv1a64:46abc9c75c82f14f" with GapLogarithmicUnitSums.vocabulary
