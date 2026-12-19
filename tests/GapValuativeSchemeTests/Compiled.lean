import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Existence and uniqueness in the valuative criterion.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuativeSchemeTests/article.tex --lean tests/GapValuativeSchemeTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuativeSchemeTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuativeSchemeTests "article.tex" "fnv1a64:efdd987832153354" with GapValuativeSchemeTests.vocabulary
