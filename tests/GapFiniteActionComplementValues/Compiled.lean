import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying set of a complement for a finite group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteActionComplementValues/article.tex --lean tests/GapFiniteActionComplementValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteActionComplementValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteActionComplementValues "article.tex" "fnv1a64:42f7bb52a4e907cb" with GapFiniteActionComplementValues.vocabulary
