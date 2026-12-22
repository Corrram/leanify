import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The upper boundary of a morphism between commuting squares.
Regenerate the pin with

    lake exe leanify prepare tests/GapSquareMorphismBoundary/article.tex --lean tests/GapSquareMorphismBoundary/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSquareMorphismBoundary.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSquareMorphismBoundary "article.tex" "fnv1a64:41ae36b42b9eaa88" with GapSquareMorphismBoundary.vocabulary
