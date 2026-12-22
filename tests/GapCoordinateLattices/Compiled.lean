import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lattices in finite real coordinate spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoordinateLattices/article.tex --lean tests/GapCoordinateLattices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoordinateLattices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoordinateLattices "article.tex" "fnv1a64:08b490f0ee8f24b4" with GapCoordinateLattices.vocabulary
