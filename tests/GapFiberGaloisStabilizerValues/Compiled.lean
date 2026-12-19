import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The stabilizer quotient of a connected Galois fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberGaloisStabilizerValues/article.tex --lean tests/GapFiberGaloisStabilizerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberGaloisStabilizerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberGaloisStabilizerValues "article.tex" "fnv1a64:bde74a614a520db6" with GapFiberGaloisStabilizerValues.vocabulary
