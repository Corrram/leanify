import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting agreement of cochains.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainAgreementRestrictions/article.tex --lean tests/GapCochainAgreementRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainAgreementRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainAgreementRestrictions "article.tex" "fnv1a64:29e1bd5ed1e6e6b8" with GapCochainAgreementRestrictions.vocabulary
