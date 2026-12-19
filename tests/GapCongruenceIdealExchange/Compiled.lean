import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ring congruences and their zero classes.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceIdealExchange/article.tex --lean tests/GapCongruenceIdealExchange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceIdealExchange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceIdealExchange "article.tex" "fnv1a64:df46d594c7f8e161" with GapCongruenceIdealExchange.vocabulary
