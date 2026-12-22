import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport between points of a Galois fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapGaloisFiberTransports/article.tex --lean tests/GapGaloisFiberTransports/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGaloisFiberTransports.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGaloisFiberTransports "article.tex" "fnv1a64:10a84611d69840d1" with GapGaloisFiberTransports.vocabulary
