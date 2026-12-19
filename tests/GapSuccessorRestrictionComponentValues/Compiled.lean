import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two comparison components of a successor extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapSuccessorRestrictionComponentValues/article.tex --lean tests/GapSuccessorRestrictionComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSuccessorRestrictionComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSuccessorRestrictionComponentValues "article.tex" "fnv1a64:40886fd69a0921f6" with GapSuccessorRestrictionComponentValues.vocabulary
