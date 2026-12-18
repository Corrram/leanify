import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Variables and diagonal costs.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstraintCostsData/article.tex --lean tests/GapConstraintCostsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstraintCostsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstraintCostsData "article.tex" "fnv1a64:9e2897be7aa90f64" with GapConstraintCostsData.vocabulary
