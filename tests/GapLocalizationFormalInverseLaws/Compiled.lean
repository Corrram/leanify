import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of a marked arrow in the model localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationFormalInverseLaws/article.tex --lean tests/GapLocalizationFormalInverseLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationFormalInverseLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationFormalInverseLaws "article.tex" "fnv1a64:ba0a945c817e1046" with GapLocalizationFormalInverseLaws.vocabulary
