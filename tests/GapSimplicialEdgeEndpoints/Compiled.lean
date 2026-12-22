import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A family of consecutive edges in an ordered simplex and a marked index.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialEdgeEndpoints/article.tex --lean tests/GapSimplicialEdgeEndpoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialEdgeEndpoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialEdgeEndpoints "article.tex" "fnv1a64:4c128ecdeb9ec7f5" with GapSimplicialEdgeEndpoints.vocabulary
