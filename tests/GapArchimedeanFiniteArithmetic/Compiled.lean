import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arithmetic in the finite valuation ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapArchimedeanFiniteArithmetic/article.tex --lean tests/GapArchimedeanFiniteArithmetic/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArchimedeanFiniteArithmetic.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArchimedeanFiniteArithmetic "article.tex" "fnv1a64:9ed153d0fd360419" with GapArchimedeanFiniteArithmetic.vocabulary
