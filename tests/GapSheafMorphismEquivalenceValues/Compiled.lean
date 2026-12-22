import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying transformation of a sheaf morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafMorphismEquivalenceValues/article.tex --lean tests/GapSheafMorphismEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafMorphismEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafMorphismEquivalenceValues "article.tex" "fnv1a64:82813c13658aed74" with GapSheafMorphismEquivalenceValues.vocabulary
