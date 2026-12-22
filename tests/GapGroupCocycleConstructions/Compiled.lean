import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Additive cocycles and coboundaries.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupCocycleConstructions/article.tex --lean tests/GapGroupCocycleConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupCocycleConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupCocycleConstructions "article.tex" "fnv1a64:3ea43d06dc0c24cc" with GapGroupCocycleConstructions.vocabulary
