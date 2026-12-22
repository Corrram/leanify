import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lift through a left fraction category on objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionLiftObjectValues/article.tex --lean tests/GapLeftFractionLiftObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionLiftObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionLiftObjectValues "article.tex" "fnv1a64:6de82a359243c889" with GapLeftFractionLiftObjectValues.vocabulary
