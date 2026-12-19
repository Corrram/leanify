import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport in a groupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapVertexGroupTransport/article.tex --lean tests/GapVertexGroupTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVertexGroupTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVertexGroupTransport "article.tex" "fnv1a64:3e6b33c5695b762d" with GapVertexGroupTransport.vocabulary
