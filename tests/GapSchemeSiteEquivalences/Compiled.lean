import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine comparison for sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeSiteEquivalences/article.tex --lean tests/GapSchemeSiteEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeSiteEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeSiteEquivalences "article.tex" "fnv1a64:8b99a91066a3d15e" with GapSchemeSiteEquivalences.vocabulary
