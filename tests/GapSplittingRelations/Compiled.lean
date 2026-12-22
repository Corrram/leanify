import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations defining the algebraic closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplittingRelations/article.tex --lean tests/GapSplittingRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplittingRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplittingRelations "article.tex" "fnv1a64:8b17850b0aced264" with GapSplittingRelations.vocabulary
