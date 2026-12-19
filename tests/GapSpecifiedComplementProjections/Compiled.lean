import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear projections along a specified complement.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpecifiedComplementProjections/article.tex --lean tests/GapSpecifiedComplementProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpecifiedComplementProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpecifiedComplementProjections "article.tex" "fnv1a64:fce15763625b952b" with GapSpecifiedComplementProjections.vocabulary
