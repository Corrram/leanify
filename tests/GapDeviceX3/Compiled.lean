import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations with an argument or a result of a bundled map type (`M →* N`, `M →+ N`, `R →+* S`, `A →ₐ[R] B`, `M →ₗ[R] N`, `E →L[K] F`, `C(X, Y)`, `ℕ →o ℕ`), said of the maps of the article: a predicate holds of the bundled map with these values, a value is taken at it (with a default stated where there is none), a bundled result is its map.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceX3/article.tex --lean tests/GapDeviceX3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceX3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceX3 "article.tex" "fnv1a64:c852a0ce0c722161" with GapDeviceX3.vocabulary
