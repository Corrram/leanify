import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Frobenius map in a regular category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularFrobeniusMaps/article.tex --lean tests/GapRegularFrobeniusMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularFrobeniusMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularFrobeniusMaps "article.tex" "fnv1a64:474dce703259b039" with GapRegularFrobeniusMaps.vocabulary
