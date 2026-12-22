import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of localizations and finite split algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationAndSplitPresentations/article.tex --lean tests/GapLocalizationAndSplitPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationAndSplitPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationAndSplitPresentations "article.tex" "fnv1a64:1039390657121fe9" with GapLocalizationAndSplitPresentations.vocabulary
