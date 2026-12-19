import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs under the cocone equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeArrowEquivalenceLegs/article.tex --lean tests/GapCoconeArrowEquivalenceLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeArrowEquivalenceLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeArrowEquivalenceLegs "article.tex" "fnv1a64:c3f18dd15e73ff8b" with GapCoconeArrowEquivalenceLegs.vocabulary
