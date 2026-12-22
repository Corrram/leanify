import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The object equivalence of a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationObjectEquivalenceValues/article.tex --lean tests/GapLocalizationObjectEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationObjectEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationObjectEquivalenceValues "article.tex" "fnv1a64:35db09373d3d4bda" with GapLocalizationObjectEquivalenceValues.vocabulary
