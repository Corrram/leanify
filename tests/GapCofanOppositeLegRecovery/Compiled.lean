import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a cofan leg from the opposite diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofanOppositeLegRecovery/article.tex --lean tests/GapCofanOppositeLegRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofanOppositeLegRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofanOppositeLegRecovery "article.tex" "fnv1a64:f467be5035c60b4e" with GapCofanOppositeLegRecovery.vocabulary
