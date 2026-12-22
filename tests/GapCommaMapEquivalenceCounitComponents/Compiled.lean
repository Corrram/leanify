import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit of the equivalence for a comma map.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaMapEquivalenceCounitComponents/article.tex --lean tests/GapCommaMapEquivalenceCounitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaMapEquivalenceCounitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaMapEquivalenceCounitComponents "article.tex" "fnv1a64:5c66623c53ee3a05" with GapCommaMapEquivalenceCounitComponents.vocabulary
