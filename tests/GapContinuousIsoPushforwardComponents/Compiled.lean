import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushforward along isomorphic continuous functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousIsoPushforwardComponents/article.tex --lean tests/GapContinuousIsoPushforwardComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousIsoPushforwardComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousIsoPushforwardComponents "article.tex" "fnv1a64:9588ce6f25f64d2c" with GapContinuousIsoPushforwardComponents.vocabulary
