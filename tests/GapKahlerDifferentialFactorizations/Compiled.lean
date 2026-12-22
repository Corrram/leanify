import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization of derivations.
Regenerate the pin with

    lake exe leanify prepare tests/GapKahlerDifferentialFactorizations/article.tex --lean tests/GapKahlerDifferentialFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKahlerDifferentialFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKahlerDifferentialFactorizations "article.tex" "fnv1a64:95207f14f79bb2d0" with GapKahlerDifferentialFactorizations.vocabulary
