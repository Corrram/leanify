import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of the strict image of a generating morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrictArrowImageLocalization/article.tex --lean tests/GapStrictArrowImageLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrictArrowImageLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrictArrowImageLocalization "article.tex" "fnv1a64:340c594d97d030d1" with GapStrictArrowImageLocalization.vocabulary
