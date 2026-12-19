import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Words and paths in a one vertex quiver.
Regenerate the pin with

    lake exe leanify prepare tests/GapLabelledLoopPaths/article.tex --lean tests/GapLabelledLoopPaths/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLabelledLoopPaths.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLabelledLoopPaths "article.tex" "fnv1a64:c0852e08eb4ed49a" with GapLabelledLoopPaths.vocabulary
