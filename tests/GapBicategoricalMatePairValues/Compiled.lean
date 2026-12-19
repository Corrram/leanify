import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mates as two cells of the adjunction bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalMatePairValues/article.tex --lean tests/GapBicategoricalMatePairValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalMatePairValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalMatePairValues "article.tex" "fnv1a64:8fa8ff413de4528a" with GapBicategoricalMatePairValues.vocabulary
