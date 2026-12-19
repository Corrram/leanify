import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushforward along a functor isomorphic to a composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousCompositeIsoPushforwardComponents/article.tex --lean tests/GapContinuousCompositeIsoPushforwardComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousCompositeIsoPushforwardComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousCompositeIsoPushforwardComponents "article.tex" "fnv1a64:9df83ff007b026e3" with GapContinuousCompositeIsoPushforwardComponents.vocabulary
