import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a functor on a join from its restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinReassemblyComponentValues/article.tex --lean tests/GapJoinReassemblyComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinReassemblyComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinReassemblyComponentValues "article.tex" "fnv1a64:90b992d81af423e0" with GapJoinReassemblyComponentValues.vocabulary
