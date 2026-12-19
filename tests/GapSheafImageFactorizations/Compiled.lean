import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a morphism of sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafImageFactorizations/article.tex --lean tests/GapSheafImageFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafImageFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafImageFactorizations "article.tex" "fnv1a64:e7a4d27f51065755" with GapSheafImageFactorizations.vocabulary
