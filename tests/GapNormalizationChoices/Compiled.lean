import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Involutions and normalization.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalizationChoices/article.tex --lean tests/GapNormalizationChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalizationChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalizationChoices "article.tex" "fnv1a64:082c322be9aed15b" with GapNormalizationChoices.vocabulary
