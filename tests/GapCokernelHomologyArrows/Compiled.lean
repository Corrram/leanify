import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cokernel descriptions of homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokernelHomologyArrows/article.tex --lean tests/GapCokernelHomologyArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokernelHomologyArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokernelHomologyArrows "article.tex" "fnv1a64:9e84791d6efb71f6" with GapCokernelHomologyArrows.vocabulary
