import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical presentations of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeModulePresentations/article.tex --lean tests/GapFreeModulePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeModulePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeModulePresentations "article.tex" "fnv1a64:adef8e12380e12cf" with GapFreeModulePresentations.vocabulary
