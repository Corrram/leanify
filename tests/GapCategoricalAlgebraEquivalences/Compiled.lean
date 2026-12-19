import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutative algebras and their coalgebra structures.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalAlgebraEquivalences/article.tex --lean tests/GapCategoricalAlgebraEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalAlgebraEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalAlgebraEquivalences "article.tex" "fnv1a64:ceac9a8398e9effc" with GapCategoricalAlgebraEquivalences.vocabulary
