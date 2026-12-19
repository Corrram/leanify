import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terminality of the constant terminal sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantTerminalSheaves/article.tex --lean tests/GapConstantTerminalSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantTerminalSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantTerminalSheaves "article.tex" "fnv1a64:9f2961cd31b43de4" with GapConstantTerminalSheaves.vocabulary
