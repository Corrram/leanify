import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatible left and right homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyAgreement/article.tex --lean tests/GapHomologyAgreement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyAgreement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyAgreement "article.tex" "fnv1a64:81fc74ced6aaa012" with GapHomologyAgreement.vocabulary
