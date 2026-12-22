import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization and restriction to principal opens.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalOpenComparisons/article.tex --lean tests/GapPrincipalOpenComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalOpenComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalOpenComparisons "article.tex" "fnv1a64:693c01a01959f23b" with GapPrincipalOpenComparisons.vocabulary
