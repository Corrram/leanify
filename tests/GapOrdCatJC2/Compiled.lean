import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC4): the object of a category that an ordered set gives, the morphism that a map of ordered sets induces.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdCatJC2/article.tex --lean tests/GapOrdCatJC2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdCatJC2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdCatJC2 "article.tex" "fnv1a64:bdf3daee0aedfac9" with GapOrdCatJC2.vocabulary
