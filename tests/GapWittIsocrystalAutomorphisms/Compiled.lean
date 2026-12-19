import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Frobenius on an isocrystal.
Regenerate the pin with

    lake exe leanify prepare tests/GapWittIsocrystalAutomorphisms/article.tex --lean tests/GapWittIsocrystalAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWittIsocrystalAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWittIsocrystalAutomorphisms "article.tex" "fnv1a64:53706d4ddc28fa65" with GapWittIsocrystalAutomorphisms.vocabulary
