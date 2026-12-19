import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a prefunctor from the corresponding quiver morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverMorphismRebundlingValues/article.tex --lean tests/GapQuiverMorphismRebundlingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverMorphismRebundlingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverMorphismRebundlingValues "article.tex" "fnv1a64:b2e8c2fdb4ec4f8e" with GapQuiverMorphismRebundlingValues.vocabulary
