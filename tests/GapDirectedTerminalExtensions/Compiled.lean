import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An extended diagram contains its cone vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedTerminalExtensions/article.tex --lean tests/GapDirectedTerminalExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedTerminalExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedTerminalExtensions "article.tex" "fnv1a64:fd73f7fbfacf251d" with GapDirectedTerminalExtensions.vocabulary
