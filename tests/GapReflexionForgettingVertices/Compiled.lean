import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the common section of a reflexive pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexionForgettingVertices/article.tex --lean tests/GapReflexionForgettingVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexionForgettingVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexionForgettingVertices "article.tex" "fnv1a64:77d3fc84704154ee" with GapReflexionForgettingVertices.vocabulary
