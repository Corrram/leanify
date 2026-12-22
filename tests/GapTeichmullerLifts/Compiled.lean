import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residues of Teichmuller lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapTeichmullerLifts/article.tex --lean tests/GapTeichmullerLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTeichmullerLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTeichmullerLifts "article.tex" "fnv1a64:4c2919fc89c91538" with GapTeichmullerLifts.vocabulary
