import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image of a localization in the fraction field.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationImages/article.tex --lean tests/GapLocalizationImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationImages "article.tex" "fnv1a64:3a7495eee6ae1fd7" with GapLocalizationImages.vocabulary
