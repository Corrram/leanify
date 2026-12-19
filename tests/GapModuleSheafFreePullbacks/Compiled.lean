import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free sheaves and sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafFreePullbacks/article.tex --lean tests/GapModuleSheafFreePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafFreePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafFreePullbacks "article.tex" "fnv1a64:d660c7e86135eb9b" with GapModuleSheafFreePullbacks.vocabulary
