import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induction at finite index.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteIndexInduction/article.tex --lean tests/GapFiniteIndexInduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteIndexInduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteIndexInduction "article.tex" "fnv1a64:fbb1b37850cf3057" with GapFiniteIndexInduction.vocabulary
