import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order isomorphisms as surjective embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapSurjectiveOrderMaps/article.tex --lean tests/GapSurjectiveOrderMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSurjectiveOrderMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSurjectiveOrderMaps "article.tex" "fnv1a64:8f839fcc722d2958" with GapSurjectiveOrderMaps.vocabulary
