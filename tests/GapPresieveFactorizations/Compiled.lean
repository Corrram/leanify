import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a presieve along a morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveFactorizations/article.tex --lean tests/GapPresieveFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveFactorizations "article.tex" "fnv1a64:766ab5ff9c06c7d7" with GapPresieveFactorizations.vocabulary
