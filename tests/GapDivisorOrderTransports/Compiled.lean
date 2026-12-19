import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order of divisor classes under a divisibility equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapDivisorOrderTransports/article.tex --lean tests/GapDivisorOrderTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDivisorOrderTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDivisorOrderTransports "article.tex" "fnv1a64:a1662bb8253518bf" with GapDivisorOrderTransports.vocabulary
