import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Direct images of sheaves of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafModulePushforwards/article.tex --lean tests/GapSheafModulePushforwards/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafModulePushforwards.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafModulePushforwards "article.tex" "fnv1a64:5b0135440c2cb90a" with GapSheafModulePushforwards.vocabulary
