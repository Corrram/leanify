import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forgetful embedding of cardinal directed posets.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalDirectedUnderlyingValues/article.tex --lean tests/GapCardinalDirectedUnderlyingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalDirectedUnderlyingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalDirectedUnderlyingValues "article.tex" "fnv1a64:920013741c20c46e" with GapCardinalDirectedUnderlyingValues.vocabulary
