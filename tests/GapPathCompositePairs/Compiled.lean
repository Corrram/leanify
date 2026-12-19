import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating concatenated paths.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathCompositePairs/article.tex --lean tests/GapPathCompositePairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathCompositePairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathCompositePairs "article.tex" "fnv1a64:208bf1e372eb3d03" with GapPathCompositePairs.vocabulary
