import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariance of descending morphism properties.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientMorphismDescent/article.tex --lean tests/GapQuotientMorphismDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientMorphismDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientMorphismDescent "article.tex" "fnv1a64:637684b63f495b07" with GapQuotientMorphismDescent.vocabulary
