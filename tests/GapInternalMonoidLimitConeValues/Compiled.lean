import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the lifted limit cone of monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalMonoidLimitConeValues/article.tex --lean tests/GapInternalMonoidLimitConeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalMonoidLimitConeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalMonoidLimitConeValues "article.tex" "fnv1a64:5038b4bf4402c6c4" with GapInternalMonoidLimitConeValues.vocabulary
