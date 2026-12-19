import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts with zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroBinaryConstructions/article.tex --lean tests/GapZeroBinaryConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroBinaryConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroBinaryConstructions "article.tex" "fnv1a64:32c2cca12c93e9bc" with GapZeroBinaryConstructions.vocabulary
