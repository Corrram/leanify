import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered colimits of commutative monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeMonoidFilteredDescents/article.tex --lean tests/GapCommutativeMonoidFilteredDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeMonoidFilteredDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeMonoidFilteredDescents "article.tex" "fnv1a64:efc3b366a6ddfaa3" with GapCommutativeMonoidFilteredDescents.vocabulary
