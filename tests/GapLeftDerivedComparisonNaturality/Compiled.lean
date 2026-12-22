import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the uniqueness comparison for left derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftDerivedComparisonNaturality/article.tex --lean tests/GapLeftDerivedComparisonNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftDerivedComparisonNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftDerivedComparisonNaturality "article.tex" "fnv1a64:86b7a5919d31d097" with GapLeftDerivedComparisonNaturality.vocabulary
