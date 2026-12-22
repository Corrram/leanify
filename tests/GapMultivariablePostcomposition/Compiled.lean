import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition in several variables.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultivariablePostcomposition/article.tex --lean tests/GapMultivariablePostcomposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultivariablePostcomposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultivariablePostcomposition "article.tex" "fnv1a64:930a2004662193b9" with GapMultivariablePostcomposition.vocabulary
