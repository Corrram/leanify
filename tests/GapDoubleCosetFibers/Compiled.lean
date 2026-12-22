import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Double cosets and quotient fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleCosetFibers/article.tex --lean tests/GapDoubleCosetFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleCosetFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleCosetFibers "article.tex" "fnv1a64:6a8ffc0aa161eab4" with GapDoubleCosetFibers.vocabulary
