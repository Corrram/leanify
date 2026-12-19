import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying limit presentation after weakening a property of the objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectPropertyLimitWeakeningValues/article.tex --lean tests/GapObjectPropertyLimitWeakeningValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectPropertyLimitWeakeningValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectPropertyLimitWeakeningValues "article.tex" "fnv1a64:1439611e5dd6b2eb" with GapObjectPropertyLimitWeakeningValues.vocabulary
