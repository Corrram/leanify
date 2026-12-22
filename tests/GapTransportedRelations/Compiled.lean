import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting relation embeddings and isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedRelations/article.tex --lean tests/GapTransportedRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedRelations "article.tex" "fnv1a64:124f786b56f6e747" with GapTransportedRelations.vocabulary
