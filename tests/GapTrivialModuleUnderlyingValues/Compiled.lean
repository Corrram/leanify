import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object underlying a trivial action.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialModuleUnderlyingValues/article.tex --lean tests/GapTrivialModuleUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialModuleUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialModuleUnderlyingValues "article.tex" "fnv1a64:33f13d636182f0ce" with GapTrivialModuleUnderlyingValues.vocabulary
