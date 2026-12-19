import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component equation for the universal colimit comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitAssemblyTriangle/article.tex --lean tests/GapColimitAssemblyTriangle/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitAssemblyTriangle.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitAssemblyTriangle "article.tex" "fnv1a64:e9e71fac45413aeb" with GapColimitAssemblyTriangle.vocabulary
