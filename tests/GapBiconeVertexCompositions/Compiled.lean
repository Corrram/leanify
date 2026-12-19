import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A morphism of the indexing category and both cone vertices.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiconeVertexCompositions/article.tex --lean tests/GapBiconeVertexCompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiconeVertexCompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiconeVertexCompositions "article.tex" "fnv1a64:1ad33f484e17a5b6" with GapBiconeVertexCompositions.vocabulary
