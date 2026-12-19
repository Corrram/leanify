import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences on residue fields of algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueAlgebraEquivalences/article.tex --lean tests/GapResidueAlgebraEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueAlgebraEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueAlgebraEquivalences "article.tex" "fnv1a64:dd560c14621b5316" with GapResidueAlgebraEquivalences.vocabulary
