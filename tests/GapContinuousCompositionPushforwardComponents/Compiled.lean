import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushforward along a composite of continuous functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousCompositionPushforwardComponents/article.tex --lean tests/GapContinuousCompositionPushforwardComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousCompositionPushforwardComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousCompositionPushforwardComponents "article.tex" "fnv1a64:7ca734798381f430" with GapContinuousCompositionPushforwardComponents.vocabulary
