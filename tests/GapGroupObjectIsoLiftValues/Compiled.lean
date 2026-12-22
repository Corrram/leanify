import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An isomorphism of group objects from its forward morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupObjectIsoLiftValues/article.tex --lean tests/GapGroupObjectIsoLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupObjectIsoLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupObjectIsoLiftValues "article.tex" "fnv1a64:a8126c9c6c13d064" with GapGroupObjectIsoLiftValues.vocabulary
