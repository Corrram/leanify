import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Applying bifunctors to cochain complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicomplexEvaluation/article.tex --lean tests/GapBicomplexEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicomplexEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicomplexEvaluation "article.tex" "fnv1a64:652bf531957fca74" with GapBicomplexEvaluation.vocabulary
