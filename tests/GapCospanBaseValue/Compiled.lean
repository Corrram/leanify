import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base functor of a transformation between two cospans.
Regenerate the pin with

    lake exe leanify prepare tests/GapCospanBaseValue/article.tex --lean tests/GapCospanBaseValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCospanBaseValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCospanBaseValue "article.tex" "fnv1a64:71f8e19e4f8f2150" with GapCospanBaseValue.vocabulary
