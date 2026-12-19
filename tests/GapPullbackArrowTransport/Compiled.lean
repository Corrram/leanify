import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback maps under arrow isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackArrowTransport/article.tex --lean tests/GapPullbackArrowTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackArrowTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackArrowTransport "article.tex" "fnv1a64:7c571988bf00bb38" with GapPullbackArrowTransport.vocabulary
