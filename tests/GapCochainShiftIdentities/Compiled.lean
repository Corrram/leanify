import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of cochain shifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainShiftIdentities/article.tex --lean tests/GapCochainShiftIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainShiftIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainShiftIdentities "article.tex" "fnv1a64:b7c6ba2b5392196b" with GapCochainShiftIdentities.vocabulary
