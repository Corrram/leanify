import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Orthogonality of bicone legs.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBicones/article.tex --lean tests/GapBinaryBicones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBicones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBicones "article.tex" "fnv1a64:7e448706e5a6597c" with GapBinaryBicones.vocabulary
