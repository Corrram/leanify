import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): principal and prime order filters, the antisymmetrization, order intervals, strictly increasing finite sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapAntisymJC1/article.tex --lean tests/GapAntisymJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAntisymJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAntisymJC1 "article.tex" "fnv1a64:87d324eae77b171d" with GapAntisymJC1.vocabulary
