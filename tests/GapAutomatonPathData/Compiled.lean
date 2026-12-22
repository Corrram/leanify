import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Paths in nondeterministic automata.
Regenerate the pin with

    lake exe leanify prepare tests/GapAutomatonPathData/article.tex --lean tests/GapAutomatonPathData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAutomatonPathData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAutomatonPathData "article.tex" "fnv1a64:dca60fcd83567c16" with GapAutomatonPathData.vocabulary
