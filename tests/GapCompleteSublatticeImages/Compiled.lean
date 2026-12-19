import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complete sublattices and inverse images.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompleteSublatticeImages/article.tex --lean tests/GapCompleteSublatticeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompleteSublatticeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompleteSublatticeImages "article.tex" "fnv1a64:028d63973013cd1c" with GapCompleteSublatticeImages.vocabulary
