import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The paired face is nondegenerate in a simplicial matching.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialMatchingFace/article.tex --lean tests/GapSimplicialMatchingFace/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialMatchingFace.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialMatchingFace "article.tex" "fnv1a64:b5d1fb1feffd715a" with GapSimplicialMatchingFace.vocabulary
