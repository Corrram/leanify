import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cocycle identity for a presheaf of groups on a triple overlap.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupCocycleComposition/article.tex --lean tests/GapGroupCocycleComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupCocycleComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupCocycleComposition "article.tex" "fnv1a64:c535b6c2d52218cb" with GapGroupCocycleComposition.vocabulary
