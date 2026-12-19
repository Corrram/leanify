import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of iterated colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedColimitComponents/article.tex --lean tests/GapIteratedColimitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedColimitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedColimitComponents "article.tex" "fnv1a64:9902ec07fee1a84c" with GapIteratedColimitComponents.vocabulary
