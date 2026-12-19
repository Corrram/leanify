import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a graded object in its single degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleDegreeMaps/article.tex --lean tests/GapSingleDegreeMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleDegreeMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleDegreeMaps "article.tex" "fnv1a64:1ccaaf661e76c37d" with GapSingleDegreeMaps.vocabulary
