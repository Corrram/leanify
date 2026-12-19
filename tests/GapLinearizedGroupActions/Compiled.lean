import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representations of group sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearizedGroupActions/article.tex --lean tests/GapLinearizedGroupActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearizedGroupActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearizedGroupActions "article.tex" "fnv1a64:b41840d956ed968c" with GapLinearizedGroupActions.vocabulary
