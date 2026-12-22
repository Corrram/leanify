import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of the trivial universe lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialLiftComponentValues/article.tex --lean tests/GapTrivialLiftComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialLiftComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialLiftComponentValues "article.tex" "fnv1a64:be47e108eec62b91" with GapTrivialLiftComponentValues.vocabulary
