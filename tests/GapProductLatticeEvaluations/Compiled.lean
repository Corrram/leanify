import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projections and bounds on products.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductLatticeEvaluations/article.tex --lean tests/GapProductLatticeEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductLatticeEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductLatticeEvaluations "article.tex" "fnv1a64:8ba692aecc9dbb58" with GapProductLatticeEvaluations.vocabulary
