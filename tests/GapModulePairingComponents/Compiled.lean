import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elements of categorical module products.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePairingComponents/article.tex --lean tests/GapModulePairingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePairingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePairingComponents "article.tex" "fnv1a64:14201318975a92ef" with GapModulePairingComponents.vocabulary
