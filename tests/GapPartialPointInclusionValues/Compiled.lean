import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A defined value under adjoining a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialPointInclusionValues/article.tex --lean tests/GapPartialPointInclusionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialPointInclusionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialPointInclusionValues "article.tex" "fnv1a64:349158737335dfda" with GapPartialPointInclusionValues.vocabulary
