import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ordered representation of monomial exponents preserves addition.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonomialExponentAddition/article.tex --lean tests/GapMonomialExponentAddition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonomialExponentAddition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonomialExponentAddition "article.tex" "fnv1a64:1fcf91188d389098" with GapMonomialExponentAddition.vocabulary
