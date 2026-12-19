import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Successors of finite indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteIndexSuccessors/article.tex --lean tests/GapFiniteIndexSuccessors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteIndexSuccessors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteIndexSuccessors "article.tex" "fnv1a64:b4c7d327f32bad17" with GapFiniteIndexSuccessors.vocabulary
