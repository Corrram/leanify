import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing a cohomology witness for a presheaf of groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseCohomologyWitnesses/article.tex --lean tests/GapInverseCohomologyWitnesses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseCohomologyWitnesses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseCohomologyWitnesses "article.tex" "fnv1a64:bc255438c433e874" with GapInverseCohomologyWitnesses.vocabulary
