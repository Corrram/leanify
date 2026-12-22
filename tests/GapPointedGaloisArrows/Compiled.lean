import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the point of a Galois object.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedGaloisArrows/article.tex --lean tests/GapPointedGaloisArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedGaloisArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedGaloisArrows "article.tex" "fnv1a64:2e67056ed0e3bb4c" with GapPointedGaloisArrows.vocabulary
