import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing monoid and group homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidCompositeImages/article.tex --lean tests/GapMonoidCompositeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidCompositeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidCompositeImages "article.tex" "fnv1a64:a735a661da38ed14" with GapMonoidCompositeImages.vocabulary
