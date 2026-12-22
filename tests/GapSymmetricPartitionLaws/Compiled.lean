import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Symmetric polynomials indexed by partitions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymmetricPartitionLaws/article.tex --lean tests/GapSymmetricPartitionLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymmetricPartitionLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymmetricPartitionLaws "article.tex" "fnv1a64:a362a6bf9159c54a" with GapSymmetricPartitionLaws.vocabulary
