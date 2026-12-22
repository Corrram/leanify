import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariant submodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapStableMonoidSubmodules/article.tex --lean tests/GapStableMonoidSubmodules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStableMonoidSubmodules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStableMonoidSubmodules "article.tex" "fnv1a64:4253da0cb185f6de" with GapStableMonoidSubmodules.vocabulary
