import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preserving products of automorphisms under fully faithful whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredGaloisAutomorphismProducts/article.tex --lean tests/GapWhiskeredGaloisAutomorphismProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredGaloisAutomorphismProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredGaloisAutomorphismProducts "article.tex" "fnv1a64:8ca6111db6ee2b40" with GapWhiskeredGaloisAutomorphismProducts.vocabulary
