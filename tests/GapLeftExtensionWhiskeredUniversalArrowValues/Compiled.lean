import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal map from absolute universality of a left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionWhiskeredUniversalArrowValues/article.tex --lean tests/GapLeftExtensionWhiskeredUniversalArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionWhiskeredUniversalArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionWhiskeredUniversalArrowValues "article.tex" "fnv1a64:95cfa5a13d39d30f" with GapLeftExtensionWhiskeredUniversalArrowValues.vocabulary
