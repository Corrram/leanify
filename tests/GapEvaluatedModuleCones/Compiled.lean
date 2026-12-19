import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits and colimits of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapEvaluatedModuleCones/article.tex --lean tests/GapEvaluatedModuleCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEvaluatedModuleCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEvaluatedModuleCones "article.tex" "fnv1a64:5d8cb5949a8c6ecc" with GapEvaluatedModuleCones.vocabulary
