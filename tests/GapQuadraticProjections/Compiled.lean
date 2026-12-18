import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quadratic isometries and Lie projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuadraticProjections/article.tex --lean tests/GapQuadraticProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuadraticProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuadraticProjections "article.tex" "fnv1a64:ab056050a19cc280" with GapQuadraticProjections.vocabulary
