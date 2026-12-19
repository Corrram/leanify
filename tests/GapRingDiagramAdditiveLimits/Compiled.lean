import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying additive limits of rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingDiagramAdditiveLimits/article.tex --lean tests/GapRingDiagramAdditiveLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingDiagramAdditiveLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingDiagramAdditiveLimits "article.tex" "fnv1a64:97271752e01d5f3e" with GapRingDiagramAdditiveLimits.vocabulary
