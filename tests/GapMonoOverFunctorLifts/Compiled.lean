import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality for monomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoOverFunctorLifts/article.tex --lean tests/GapMonoOverFunctorLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoOverFunctorLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoOverFunctorLifts "article.tex" "fnv1a64:40ac97f19a46f63f" with GapMonoOverFunctorLifts.vocabulary
