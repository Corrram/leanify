import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition of costructured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowPostcomposition/article.tex --lean tests/GapCostructuredArrowPostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowPostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowPostcomposition "article.tex" "fnv1a64:62d6a067cc64066c" with GapCostructuredArrowPostcomposition.vocabulary
