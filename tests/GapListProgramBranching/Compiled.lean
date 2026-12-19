import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Branches and return.
Regenerate the pin with

    lake exe leanify prepare tests/GapListProgramBranching/article.tex --lean tests/GapListProgramBranching/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListProgramBranching.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListProgramBranching "article.tex" "fnv1a64:24cc48eb4185d48c" with GapListProgramBranching.vocabulary
