import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials in a tower of algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapDifferentialBaseChange/article.tex --lean tests/GapDifferentialBaseChange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDifferentialBaseChange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDifferentialBaseChange "article.tex" "fnv1a64:2f665eb1504c899f" with GapDifferentialBaseChange.vocabulary
