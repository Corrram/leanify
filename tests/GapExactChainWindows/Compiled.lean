import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exactness on two consecutive arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactChainWindows/article.tex --lean tests/GapExactChainWindows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactChainWindows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactChainWindows "article.tex" "fnv1a64:9c64759804d2ba76" with GapExactChainWindows.vocabulary
