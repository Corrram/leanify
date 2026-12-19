import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A natural family of arrows parameterized by a functor to sets and a chosen parameter.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorObjectApplicationAssembly/article.tex --lean tests/GapFunctorObjectApplicationAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorObjectApplicationAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorObjectApplicationAssembly "article.tex" "fnv1a64:2b9498bf8ae6e249" with GapFunctorObjectApplicationAssembly.vocabulary
