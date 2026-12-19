import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of induced Galois automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedGaloisAutomorphisms/article.tex --lean tests/GapInducedGaloisAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedGaloisAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedGaloisAutomorphisms "article.tex" "fnv1a64:15a2d4daf4ed9992" with GapInducedGaloisAutomorphisms.vocabulary
