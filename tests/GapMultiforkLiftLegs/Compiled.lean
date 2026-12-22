import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The components of the universal lift to a multifork.
Regenerate the pin with

    lake exe leanify prepare tests/GapMultiforkLiftLegs/article.tex --lean tests/GapMultiforkLiftLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMultiforkLiftLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMultiforkLiftLegs "article.tex" "fnv1a64:09a57a4b54418d37" with GapMultiforkLiftLegs.vocabulary
