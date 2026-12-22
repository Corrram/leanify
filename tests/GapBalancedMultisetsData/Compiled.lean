import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pairs of multisets of equal size.
Regenerate the pin with

    lake exe leanify prepare tests/GapBalancedMultisetsData/article.tex --lean tests/GapBalancedMultisetsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBalancedMultisetsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBalancedMultisetsData "article.tex" "fnv1a64:178934ea89e6089c" with GapBalancedMultisetsData.vocabulary
