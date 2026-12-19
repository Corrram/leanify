import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): IntermediateFieldIntersectionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntermediateFieldIntersectionAssembly/article.tex --lean tests/GapIntermediateFieldIntersectionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntermediateFieldIntersectionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntermediateFieldIntersectionAssembly "article.tex" "fnv1a64:d77102fed0da8adf" with GapIntermediateFieldIntersectionAssembly.vocabulary
