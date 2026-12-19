import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Blocks of three consecutive terms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteComplexBlocks/article.tex --lean tests/GapFiniteComplexBlocks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteComplexBlocks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteComplexBlocks "article.tex" "fnv1a64:0d10653537918c9f" with GapFiniteComplexBlocks.vocabulary
