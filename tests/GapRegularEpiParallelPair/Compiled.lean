import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The parallel pair of a regular epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularEpiParallelPair/article.tex --lean tests/GapRegularEpiParallelPair/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularEpiParallelPair.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularEpiParallelPair "article.tex" "fnv1a64:733ff08975f9f412" with GapRegularEpiParallelPair.vocabulary
