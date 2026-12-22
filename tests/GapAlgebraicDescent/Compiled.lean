import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Echelon forms and universal maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraicDescent/article.tex --lean tests/GapAlgebraicDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraicDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraicDescent "article.tex" "fnv1a64:fee527d0ebe1e92b" with GapAlgebraicDescent.vocabulary
