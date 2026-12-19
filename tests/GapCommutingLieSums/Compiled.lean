import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sums of commuting Lie subalgebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutingLieSums/article.tex --lean tests/GapCommutingLieSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutingLieSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutingLieSums "article.tex" "fnv1a64:f1c9cd9fbb90cdf3" with GapCommutingLieSums.vocabulary
