import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normed modules, CW complexes, localizations away from an element, valued rings, covering maps, cocycles, matrices of size two.
Regenerate the pin with

    lake exe leanify prepare tests/GapTail4/article.tex --lean tests/GapTail4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTail4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTail4 "article.tex" "fnv1a64:7ad194903be6b11d" with GapTail4.vocabulary
