import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): measurable joins, meets and quotients, closed sets approximable from above, analytic and measurably separable sets, and the extended (semi)normed monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMeasure3/article.tex --lean tests/GapMeasure3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMeasure3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMeasure3 "article.tex" "fnv1a64:3c61a99fd200c87f" with GapMeasure3.vocabulary
