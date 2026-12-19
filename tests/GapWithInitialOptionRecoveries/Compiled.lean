import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects after adjoining an initial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithInitialOptionRecoveries/article.tex --lean tests/GapWithInitialOptionRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithInitialOptionRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithInitialOptionRecoveries "article.tex" "fnv1a64:d71ac5fdbdfe2688" with GapWithInitialOptionRecoveries.vocabulary
