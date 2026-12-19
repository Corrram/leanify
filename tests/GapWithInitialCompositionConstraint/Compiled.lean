import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composition constraint for adjoining initial objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithInitialCompositionConstraint/article.tex --lean tests/GapWithInitialCompositionConstraint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithInitialCompositionConstraint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithInitialCompositionConstraint "article.tex" "fnv1a64:9f2e852d00d6831c" with GapWithInitialCompositionConstraint.vocabulary
