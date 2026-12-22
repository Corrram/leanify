import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reading a monoid action as a functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionFunctorComponents/article.tex --lean tests/GapActionFunctorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionFunctorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionFunctorComponents "article.tex" "fnv1a64:c6e990392976fd10" with GapActionFunctorComponents.vocabulary
