import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The isomorphism of objects equal in the skeleton.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkeletonEqualityIsomorphisms/article.tex --lean tests/GapSkeletonEqualityIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkeletonEqualityIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkeletonEqualityIsomorphisms "article.tex" "fnv1a64:ca0fe4ae30057b2c" with GapSkeletonEqualityIsomorphisms.vocabulary
