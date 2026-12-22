import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting cones along isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedConeVertices/article.tex --lean tests/GapTransportedConeVertices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedConeVertices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedConeVertices "article.tex" "fnv1a64:e4a1cb7a718c4892" with GapTransportedConeVertices.vocabulary
