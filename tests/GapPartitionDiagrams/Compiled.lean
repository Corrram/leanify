import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partitions and Young diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartitionDiagrams/article.tex --lean tests/GapPartitionDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartitionDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartitionDiagrams "article.tex" "fnv1a64:654018e364aeedcc" with GapPartitionDiagrams.vocabulary
