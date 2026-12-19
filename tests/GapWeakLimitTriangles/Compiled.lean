import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring through a weak limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakLimitTriangles/article.tex --lean tests/GapWeakLimitTriangles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakLimitTriangles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakLimitTriangles "article.tex" "fnv1a64:b70f19b86f337ef0" with GapWeakLimitTriangles.vocabulary
