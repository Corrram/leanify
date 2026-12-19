import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering multicofork legs from a coproduct presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulticoforkLegReconstruction/article.tex --lean tests/GapMulticoforkLegReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulticoforkLegReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulticoforkLegReconstruction "article.tex" "fnv1a64:41773ed7def9661b" with GapMulticoforkLegReconstruction.vocabulary
