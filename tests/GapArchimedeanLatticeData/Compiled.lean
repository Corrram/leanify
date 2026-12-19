import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral points and the exponential chart.
Regenerate the pin with

    lake exe leanify prepare tests/GapArchimedeanLatticeData/article.tex --lean tests/GapArchimedeanLatticeData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArchimedeanLatticeData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArchimedeanLatticeData "article.tex" "fnv1a64:8084da67c8748f48" with GapArchimedeanLatticeData.vocabulary
