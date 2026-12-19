import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward isomorphism in the category of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionLocalizationIsoValues/article.tex --lean tests/GapFractionLocalizationIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionLocalizationIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionLocalizationIsoValues "article.tex" "fnv1a64:7053703d8727c0a5" with GapFractionLocalizationIsoValues.vocabulary
