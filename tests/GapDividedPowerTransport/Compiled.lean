import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport and exponentials of divided powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapDividedPowerTransport/article.tex --lean tests/GapDividedPowerTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDividedPowerTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDividedPowerTransport "article.tex" "fnv1a64:fc6e5c8387fbfcc8" with GapDividedPowerTransport.vocabulary
