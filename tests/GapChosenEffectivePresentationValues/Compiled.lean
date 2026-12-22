import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Effectivity of the chosen presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenEffectivePresentationValues/article.tex --lean tests/GapChosenEffectivePresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenEffectivePresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenEffectivePresentationValues "article.tex" "fnv1a64:acab10a5705a6464" with GapChosenEffectivePresentationValues.vocabulary
