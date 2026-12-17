import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Hereditarily finite lists and sets with atoms.
Regenerate the pin with

    lake exe leanify prepare tests/GapAtomListData/article.tex --lean tests/GapAtomListData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAtomListData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAtomListData "article.tex" "fnv1a64:1762cc5b0ea0e535" with GapAtomListData.vocabulary
