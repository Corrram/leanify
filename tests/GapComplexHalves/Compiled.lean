import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction to the two halves of a complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexHalves/article.tex --lean tests/GapComplexHalves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexHalves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexHalves "article.tex" "fnv1a64:0286498ff276b0e2" with GapComplexHalves.vocabulary
