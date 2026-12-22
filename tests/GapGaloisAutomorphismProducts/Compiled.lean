import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicativity of the induced automorphism map.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisAutomorphismProducts/article.tex --lean tests/GapGaloisAutomorphismProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisAutomorphismProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisAutomorphismProducts "article.tex" "fnv1a64:87c94848d1008be0" with GapGaloisAutomorphismProducts.vocabulary
