import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A morphism commuting with the differentials of two shifted objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialMorphismSquare/article.tex --lean tests/GapDifferentialMorphismSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialMorphismSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialMorphismSquare "article.tex" "fnv1a64:37482cad412cd680" with GapDifferentialMorphismSquare.vocabulary
