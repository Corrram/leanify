import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terminal objects and opposite categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalObjectDuality/article.tex --lean tests/GapTerminalObjectDuality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalObjectDuality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalObjectDuality "article.tex" "fnv1a64:fb9670bdc2586474" with GapTerminalObjectDuality.vocabulary
