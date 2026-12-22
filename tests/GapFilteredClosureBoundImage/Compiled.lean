import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality at a common upper bound in the filtered closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredClosureBoundImage/article.tex --lean tests/GapFilteredClosureBoundImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredClosureBoundImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredClosureBoundImage "article.tex" "fnv1a64:dda7be3a248cafff" with GapFilteredClosureBoundImage.vocabulary
