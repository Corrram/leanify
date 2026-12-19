import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection to a finite Galois group.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisLimitProjections/article.tex --lean tests/GapGaloisLimitProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisLimitProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisLimitProjections "article.tex" "fnv1a64:5cfd6607f604f667" with GapGaloisLimitProjections.vocabulary
