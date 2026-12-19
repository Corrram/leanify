import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a fiber point by Galois evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisFiberAutomorphismComponents/article.tex --lean tests/GapGaloisFiberAutomorphismComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisFiberAutomorphismComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisFiberAutomorphismComponents "article.tex" "fnv1a64:596be23190451c01" with GapGaloisFiberAutomorphismComponents.vocabulary
