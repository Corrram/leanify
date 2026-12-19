import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action of the enriched identity functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedIdentityMaps/article.tex --lean tests/GapEnrichedIdentityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedIdentityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedIdentityMaps "article.tex" "fnv1a64:617aedc6400e3f13" with GapEnrichedIdentityMaps.vocabulary
