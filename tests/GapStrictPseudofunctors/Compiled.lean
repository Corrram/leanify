import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing strict pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictPseudofunctors/article.tex --lean tests/GapStrictPseudofunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictPseudofunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictPseudofunctors "article.tex" "fnv1a64:77c399caad05315a" with GapStrictPseudofunctors.vocabulary
