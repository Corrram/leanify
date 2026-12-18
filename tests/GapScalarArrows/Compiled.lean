import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows of modules and algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalarArrows/article.tex --lean tests/GapScalarArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalarArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalarArrows "article.tex" "fnv1a64:05b18205f81e752e" with GapScalarArrows.vocabulary
