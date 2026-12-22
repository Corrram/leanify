import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyQuotientFactorizations/article.tex --lean tests/GapHomotopyQuotientFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyQuotientFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyQuotientFactorizations "article.tex" "fnv1a64:1617883fa0bb5de7" with GapHomotopyQuotientFactorizations.vocabulary
