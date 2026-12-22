import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting the continuous action on a Galois fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousGaloisFibers/article.tex --lean tests/GapContinuousGaloisFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousGaloisFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousGaloisFibers "article.tex" "fnv1a64:6ab0084932d362a5" with GapContinuousGaloisFibers.vocabulary
