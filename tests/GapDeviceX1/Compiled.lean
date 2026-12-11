import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations with an argument or a result of a bundled map type (`M →* N`, `M →+ N`, `R →+* S`, `A →ₐ[R] B`, `M →ₗ[R] N`, `E →L[K] F`, `C(X, Y)`, `ℕ →o ℕ`), said of the maps of the article: a predicate holds of the bundled map with these values, a value is taken at it (with a default stated where there is none), a bundled result is its map.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceX1/article.tex --lean tests/GapDeviceX1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceX1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceX1 "article.tex" "fnv1a64:c68f313714e522cd" with GapDeviceX1.vocabulary
