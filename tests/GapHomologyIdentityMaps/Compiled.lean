import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps of homology objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyIdentityMaps/article.tex --lean tests/GapHomologyIdentityMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyIdentityMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyIdentityMaps "article.tex" "fnv1a64:adbd0e0769e4f742" with GapHomologyIdentityMaps.vocabulary
