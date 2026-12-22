import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A singleton in the poset of small subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalDirectedSingletonValues/article.tex --lean tests/GapCardinalDirectedSingletonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalDirectedSingletonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalDirectedSingletonValues "article.tex" "fnv1a64:cc3e28ff72f2e997" with GapCardinalDirectedSingletonValues.vocabulary
