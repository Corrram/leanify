import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison maps of pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryFunctors/article.tex --lean tests/GapBicategoryFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryFunctors "article.tex" "fnv1a64:af50d69283236ec2" with GapBicategoryFunctors.vocabulary
