import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying map of identity in pointed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedUnderlyingIdentityValues/article.tex --lean tests/GapPointedUnderlyingIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedUnderlyingIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedUnderlyingIdentityValues "article.tex" "fnv1a64:2e9828409fca884b" with GapPointedUnderlyingIdentityValues.vocabulary
