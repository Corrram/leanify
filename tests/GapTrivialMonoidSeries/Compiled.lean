import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Trivial monoid algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialMonoidSeries/article.tex --lean tests/GapTrivialMonoidSeries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialMonoidSeries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialMonoidSeries "article.tex" "fnv1a64:0dd7de4d5d467676" with GapTrivialMonoidSeries.vocabulary
