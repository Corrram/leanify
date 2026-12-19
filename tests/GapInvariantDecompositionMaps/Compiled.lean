import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms of fully invariant summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvariantDecompositionMaps/article.tex --lean tests/GapInvariantDecompositionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvariantDecompositionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvariantDecompositionMaps "article.tex" "fnv1a64:4c393aa84a70f1cf" with GapInvariantDecompositionMaps.vocabulary
