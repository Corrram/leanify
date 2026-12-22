import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two isomorphisms of a structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowDoubleTransport/article.tex --lean tests/GapStructuredArrowDoubleTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowDoubleTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowDoubleTransport "article.tex" "fnv1a64:1a00ad8e71e46216" with GapStructuredArrowDoubleTransport.vocabulary
