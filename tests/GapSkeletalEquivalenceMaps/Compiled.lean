import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of a skeletal equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkeletalEquivalenceMaps/article.tex --lean tests/GapSkeletalEquivalenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkeletalEquivalenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkeletalEquivalenceMaps "article.tex" "fnv1a64:841dd3eae8e68698" with GapSkeletalEquivalenceMaps.vocabulary
