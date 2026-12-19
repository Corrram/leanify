import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A bicone with a specified summand.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductionSection/article.tex --lean tests/GapBiproductionSection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductionSection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductionSection "article.tex" "fnv1a64:643428a10b13ccf4" with GapBiproductionSection.vocabulary
