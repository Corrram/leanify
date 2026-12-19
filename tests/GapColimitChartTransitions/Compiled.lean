import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Gluing colimits over affine charts.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitChartTransitions/article.tex --lean tests/GapColimitChartTransitions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitChartTransitions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitChartTransitions "article.tex" "fnv1a64:738f424414fb12f0" with GapColimitChartTransitions.vocabulary
