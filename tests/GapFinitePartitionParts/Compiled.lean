import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Parts of finite partitions and labeled occurrences.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinitePartitionParts/article.tex --lean tests/GapFinitePartitionParts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinitePartitionParts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinitePartitionParts "article.tex" "fnv1a64:573a3930da6f28f9" with GapFinitePartitionParts.vocabulary
