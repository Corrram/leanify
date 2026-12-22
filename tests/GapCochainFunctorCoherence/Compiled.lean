import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Concentration and composition of functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainFunctorCoherence/article.tex --lean tests/GapCochainFunctorCoherence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainFunctorCoherence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainFunctorCoherence "article.tex" "fnv1a64:b77f5941eb82933f" with GapCochainFunctorCoherence.vocabulary
