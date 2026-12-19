import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relative covers and base change.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeRelativePullbacksProp/article.tex --lean tests/GapSchemeRelativePullbacksProp/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeRelativePullbacksProp.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeRelativePullbacksProp "article.tex" "fnv1a64:166b215b9a50bc32" with GapSchemeRelativePullbacksProp.vocabulary
