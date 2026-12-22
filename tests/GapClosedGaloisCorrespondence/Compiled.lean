import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Closed subgroups in Galois theory.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedGaloisCorrespondence/article.tex --lean tests/GapClosedGaloisCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedGaloisCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedGaloisCorrespondence "article.tex" "fnv1a64:a58cfe3d01cf4166" with GapClosedGaloisCorrespondence.vocabulary
