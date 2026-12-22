import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a natural isomorphism assembled across a sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumIsomorphismAssembly/article.tex --lean tests/GapSumIsomorphismAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumIsomorphismAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumIsomorphismAssembly "article.tex" "fnv1a64:3d3ccb4dd7b3282d" with GapSumIsomorphismAssembly.vocabulary
