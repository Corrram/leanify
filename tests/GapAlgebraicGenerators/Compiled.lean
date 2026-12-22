import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators of simple subextensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicGenerators/article.tex --lean tests/GapAlgebraicGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicGenerators "article.tex" "fnv1a64:90f5978ff1ee0ee2" with GapAlgebraicGenerators.vocabulary
