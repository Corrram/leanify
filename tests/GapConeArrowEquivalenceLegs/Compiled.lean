import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs under the cone equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeArrowEquivalenceLegs/article.tex --lean tests/GapConeArrowEquivalenceLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeArrowEquivalenceLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeArrowEquivalenceLegs "article.tex" "fnv1a64:154ebf949f902eab" with GapConeArrowEquivalenceLegs.vocabulary
