import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering multifork legs from a product presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultiforkLegReconstruction/article.tex --lean tests/GapMultiforkLegReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultiforkLegReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultiforkLegReconstruction "article.tex" "fnv1a64:3cac2028a58a1335" with GapMultiforkLegReconstruction.vocabulary
