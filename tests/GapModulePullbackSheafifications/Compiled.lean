import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Construction of pullback by sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePullbackSheafifications/article.tex --lean tests/GapModulePullbackSheafifications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePullbackSheafifications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePullbackSheafifications "article.tex" "fnv1a64:0d6c30a07adef187" with GapModulePullbackSheafifications.vocabulary
