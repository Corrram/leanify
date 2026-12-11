import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger said through the map device (wave 1 of full Mathlib support, 2026-12-09): a predicate of a bundled map holds of the bundled map with the values of a map of the article, a value is taken at it: power series under a ring homomorphism, perfection maps, arithmetic Frobenius elements, the standard characters of the integers modulo n, Mahler measures under a ring homomorphism, quotient homomorphisms of seminormed groups, generalized eigenvalues, bounded ring homomorphisms, quasi-finiteness at a prime, mixed and unmixed complex embeddings, the relative derived set.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceWZ1/article.tex --lean tests/GapDeviceWZ1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceWZ1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceWZ1 "article.tex" "fnv1a64:924c8432be018b6b" with GapDeviceWZ1.vocabulary
