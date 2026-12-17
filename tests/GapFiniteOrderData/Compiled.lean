import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extended integers, finite chains and initial segments.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteOrderData/article.tex --lean tests/GapFiniteOrderData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteOrderData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteOrderData "article.tex" "fnv1a64:e65fe83240098b51" with GapFiniteOrderData.vocabulary
