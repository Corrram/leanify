import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Common denominators for Ore fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreCommonDenominators/article.tex --lean tests/GapOreCommonDenominators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreCommonDenominators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreCommonDenominators "article.tex" "fnv1a64:5faeed3d50dfa01a" with GapOreCommonDenominators.vocabulary
