import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment C: further classes as phrases of types: properties of
topological spaces, measurable spaces (discrete, countably separated, separating points) and
normed structures (multiplicative normed groups, seminormed and non-unital normed rings).
Regenerate the pin with

    lake exe leanify prepare tests/GapMeasurable/article.tex --lean tests/GapMeasurable/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMeasurable.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMeasurable "article.tex" "fnv1a64:1931121a6fb64194" with GapMeasurable.vocabulary
