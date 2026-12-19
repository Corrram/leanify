import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cochains involving a complex concentrated in one degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleComplexCochains/article.tex --lean tests/GapSingleComplexCochains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleComplexCochains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleComplexCochains "article.tex" "fnv1a64:5349de2ec45b0026" with GapSingleComplexCochains.vocabulary
