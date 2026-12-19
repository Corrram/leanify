import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity relation in the path presentation of a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationIdentityReduction/article.tex --lean tests/GapLocalizationIdentityReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationIdentityReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationIdentityReduction "article.tex" "fnv1a64:1c54e5bc40fbe1e9" with GapLocalizationIdentityReduction.vocabulary
