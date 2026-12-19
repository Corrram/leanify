import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of precomposition by a localization functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationWhiskeringComponents/article.tex --lean tests/GapLocalizationWhiskeringComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationWhiskeringComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationWhiskeringComponents "article.tex" "fnv1a64:1af0556caf41c32a" with GapLocalizationWhiskeringComponents.vocabulary
