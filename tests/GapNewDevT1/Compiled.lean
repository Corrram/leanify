import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger whose Mathlib declarations take or give an element of a quotient, a type synonym, a basis or a partial bijection (wave 3 of full Mathlib support, 2026-12-09): an element of a quotient by a representative (the class as the set of its representatives), elements of a type synonym by their values, a basis as a family of vectors, a partial bijection by its map with its source and target.
Regenerate the pin with

    lake exe leanify prepare tests/GapNewDevT1/article.tex --lean tests/GapNewDevT1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNewDevT1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNewDevT1 "article.tex" "fnv1a64:4ef1bd5cb52cec07" with GapNewDevT1.vocabulary
