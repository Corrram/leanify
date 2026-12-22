import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition in commutative groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupValuedPostcomposition/article.tex --lean tests/GapGroupValuedPostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupValuedPostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupValuedPostcomposition "article.tex" "fnv1a64:5116c56f8b0bade2" with GapGroupValuedPostcomposition.vocabulary
