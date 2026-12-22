import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nonzero natural denominators.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularNaturalDenominators/article.tex --lean tests/GapRegularNaturalDenominators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularNaturalDenominators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularNaturalDenominators "article.tex" "fnv1a64:0bd601143dace0ee" with GapRegularNaturalDenominators.vocabulary
