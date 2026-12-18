import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Moving opposition across a diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorVariance/article.tex --lean tests/GapFunctorVariance/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorVariance.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorVariance "article.tex" "fnv1a64:b066b26c06830e21" with GapFunctorVariance.vocabulary
