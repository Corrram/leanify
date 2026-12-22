import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local algebra equivalences with and without base localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationScalarEquivalences/article.tex --lean tests/GapLocalizationScalarEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationScalarEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationScalarEquivalences "article.tex" "fnv1a64:7332487c6c5d0a80" with GapLocalizationScalarEquivalences.vocabulary
