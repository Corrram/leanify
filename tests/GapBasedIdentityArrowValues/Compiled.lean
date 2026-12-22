import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity based functor on arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapBasedIdentityArrowValues/article.tex --lean tests/GapBasedIdentityArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBasedIdentityArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBasedIdentityArrowValues "article.tex" "fnv1a64:97f6ea3e49995b70" with GapBasedIdentityArrowValues.vocabulary
