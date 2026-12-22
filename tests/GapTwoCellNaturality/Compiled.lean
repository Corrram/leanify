import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparisons and naturality.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoCellNaturality/article.tex --lean tests/GapTwoCellNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoCellNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoCellNaturality "article.tex" "fnv1a64:6462a03543bf2d37" with GapTwoCellNaturality.vocabulary
