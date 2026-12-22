import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two distinguished legs of a bicone at an indexing object.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeVertexIdentities/article.tex --lean tests/GapBiconeVertexIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeVertexIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeVertexIdentities "article.tex" "fnv1a64:42f925248fe37c15" with GapBiconeVertexIdentities.vocabulary
