import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Agreement of two coset actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapCosetActionAgreement/article.tex --lean tests/GapCosetActionAgreement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCosetActionAgreement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCosetActionAgreement "article.tex" "fnv1a64:b05e4d6cca1e100a" with GapCosetActionAgreement.vocabulary
