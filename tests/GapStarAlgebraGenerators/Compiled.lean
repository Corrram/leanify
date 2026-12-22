import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Star closure and generated subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapStarAlgebraGenerators/article.tex --lean tests/GapStarAlgebraGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStarAlgebraGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStarAlgebraGenerators "article.tex" "fnv1a64:9b6920ea4bf9a094" with GapStarAlgebraGenerators.vocabulary
