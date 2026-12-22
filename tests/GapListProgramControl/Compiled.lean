import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Program control.
Regenerate the pin with

    lake exe leanify prepare tests/GapListProgramControl/article.tex --lean tests/GapListProgramControl/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListProgramControl.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListProgramControl "article.tex" "fnv1a64:6c40d4f61be51404" with GapListProgramControl.vocabulary
