import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Products and coproducts of set functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwisePairs/article.tex --lean tests/GapPointwisePairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwisePairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwisePairs "article.tex" "fnv1a64:44069df001e7015f" with GapPointwisePairs.vocabulary
