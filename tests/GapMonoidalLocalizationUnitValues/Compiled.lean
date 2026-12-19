import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The induced unit isomorphism after monoidal localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalLocalizationUnitValues/article.tex --lean tests/GapMonoidalLocalizationUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalLocalizationUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalLocalizationUnitValues "article.tex" "fnv1a64:7b618c7233f19f07" with GapMonoidalLocalizationUnitValues.vocabulary
