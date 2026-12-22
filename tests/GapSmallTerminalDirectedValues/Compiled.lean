import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Testing small directed posets with a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallTerminalDirectedValues/article.tex --lean tests/GapSmallTerminalDirectedValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallTerminalDirectedValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallTerminalDirectedValues "article.tex" "fnv1a64:12ff90900795912c" with GapSmallTerminalDirectedValues.vocabulary
