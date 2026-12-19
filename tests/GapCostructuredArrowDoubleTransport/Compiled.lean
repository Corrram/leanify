import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two isomorphisms of a costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredArrowDoubleTransport/article.tex --lean tests/GapCostructuredArrowDoubleTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredArrowDoubleTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredArrowDoubleTransport "article.tex" "fnv1a64:2dceb72e9e0292be" with GapCostructuredArrowDoubleTransport.vocabulary
