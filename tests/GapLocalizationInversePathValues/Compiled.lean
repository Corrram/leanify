import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting an inverse generator to an inverting functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationInversePathValues/article.tex --lean tests/GapLocalizationInversePathValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationInversePathValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationInversePathValues "article.tex" "fnv1a64:5d5897e90fed9c3a" with GapLocalizationInversePathValues.vocabulary
