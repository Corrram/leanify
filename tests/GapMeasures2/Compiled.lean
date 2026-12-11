import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fundamental interiors and frontiers, Besicovitch coverings, almost everywhere measurable representatives, measures bound on a measurable space.
Regenerate the pin with

    lake exe leanify prepare tests/GapMeasures2/article.tex --lean tests/GapMeasures2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMeasures2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMeasures2 "article.tex" "fnv1a64:b1c48093032a166f" with GapMeasures2.vocabulary
