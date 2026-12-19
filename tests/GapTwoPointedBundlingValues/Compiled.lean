import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying set of a set with two distinguished points.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoPointedBundlingValues/article.tex --lean tests/GapTwoPointedBundlingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoPointedBundlingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoPointedBundlingValues "article.tex" "fnv1a64:e8a95484424365aa" with GapTwoPointedBundlingValues.vocabulary
