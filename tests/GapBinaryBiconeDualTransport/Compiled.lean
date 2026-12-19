import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport and duality commute on binary bicone legs.
Regenerate the pin with

    lake exe leanify prepare tests/GapBinaryBiconeDualTransport/article.tex --lean tests/GapBinaryBiconeDualTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBinaryBiconeDualTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBinaryBiconeDualTransport "article.tex" "fnv1a64:0723870b18adc365" with GapBinaryBiconeDualTransport.vocabulary
