import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying set valued presheaf isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetDenseSheafIsomorphismValues/article.tex --lean tests/GapSetDenseSheafIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetDenseSheafIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetDenseSheafIsomorphismValues "article.tex" "fnv1a64:4407c60e8eac6d88" with GapSetDenseSheafIsomorphismValues.vocabulary
