import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nonunital star homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalStarFormulas/article.tex --lean tests/GapNonunitalStarFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalStarFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalStarFormulas "article.tex" "fnv1a64:1c8192370b8793d2" with GapNonunitalStarFormulas.vocabulary
