import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Completing product one tuples.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompletingProductOneTuples/article.tex --lean tests/GapCompletingProductOneTuples/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompletingProductOneTuples.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompletingProductOneTuples "article.tex" "fnv1a64:a98b5ca80d8931af" with GapCompletingProductOneTuples.vocabulary
