import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Output encoding on a stack machine.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackOutputData/article.tex --lean tests/GapStackOutputData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackOutputData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackOutputData "article.tex" "fnv1a64:593041c301693b69" with GapStackOutputData.vocabulary
