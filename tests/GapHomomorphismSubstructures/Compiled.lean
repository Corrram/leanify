import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ranges and equalizers of homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomomorphismSubstructures/article.tex --lean tests/GapHomomorphismSubstructures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomomorphismSubstructures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomomorphismSubstructures "article.tex" "fnv1a64:f57d15f8b929163f" with GapHomomorphismSubstructures.vocabulary
