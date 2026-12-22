import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a filtered colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredMonoidFactorizations/article.tex --lean tests/GapFilteredMonoidFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredMonoidFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredMonoidFactorizations "article.tex" "fnv1a64:6ae570c3968e9d5b" with GapFilteredMonoidFactorizations.vocabulary
