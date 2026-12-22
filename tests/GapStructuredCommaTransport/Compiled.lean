import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Left legs of transported structured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredCommaTransport/article.tex --lean tests/GapStructuredCommaTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredCommaTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredCommaTransport "article.tex" "fnv1a64:c32db59aebc56b5d" with GapStructuredCommaTransport.vocabulary
