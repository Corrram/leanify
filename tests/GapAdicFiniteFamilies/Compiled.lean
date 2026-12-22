import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite products and sums under adic completion.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdicFiniteFamilies/article.tex --lean tests/GapAdicFiniteFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdicFiniteFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdicFiniteFamilies "article.tex" "fnv1a64:c26ac5a56eaf080b" with GapAdicFiniteFamilies.vocabulary
