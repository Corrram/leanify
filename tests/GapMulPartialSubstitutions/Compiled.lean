import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Partial letter substitutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulPartialSubstitutions/article.tex --lean tests/GapMulPartialSubstitutions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulPartialSubstitutions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulPartialSubstitutions "article.tex" "fnv1a64:a6fb61680d99fb1d" with GapMulPartialSubstitutions.vocabulary
