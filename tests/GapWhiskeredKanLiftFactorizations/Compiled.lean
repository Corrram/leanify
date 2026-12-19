import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a whiskered Kan lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredKanLiftFactorizations/article.tex --lean tests/GapWhiskeredKanLiftFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredKanLiftFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredKanLiftFactorizations "article.tex" "fnv1a64:faee51c2c63a276d" with GapWhiskeredKanLiftFactorizations.vocabulary
