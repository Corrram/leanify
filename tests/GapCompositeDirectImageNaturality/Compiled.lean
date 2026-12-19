import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of direct image comparison for composable maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeDirectImageNaturality/article.tex --lean tests/GapCompositeDirectImageNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeDirectImageNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeDirectImageNaturality "article.tex" "fnv1a64:8aaaddff0ba959a1" with GapCompositeDirectImageNaturality.vocabulary
