import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products of arrows in a class of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductStability/article.tex --lean tests/GapProductStability/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductStability.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductStability "article.tex" "fnv1a64:c68878606ad1718b" with GapProductStability.vocabulary
