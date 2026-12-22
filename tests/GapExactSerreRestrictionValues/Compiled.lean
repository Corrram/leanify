import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying functor of restriction along a Serre localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactSerreRestrictionValues/article.tex --lean tests/GapExactSerreRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactSerreRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactSerreRestrictionValues "article.tex" "fnv1a64:5864a9e1d7cc0531" with GapExactSerreRestrictionValues.vocabulary
