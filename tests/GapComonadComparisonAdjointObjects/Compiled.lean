import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left comparison functor and its right adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadComparisonAdjointObjects/article.tex --lean tests/GapComonadComparisonAdjointObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadComparisonAdjointObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadComparisonAdjointObjects "article.tex" "fnv1a64:e4be0a190f726f64" with GapComonadComparisonAdjointObjects.vocabulary
