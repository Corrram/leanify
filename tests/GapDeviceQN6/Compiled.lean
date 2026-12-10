import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, 2026-12-10, batch QN checkpoint 3): the class of commutative semigroups and the subsemigroup of squares, and the Weierstrass division and preparation of power series over a local ring complete for its maximal ideal, with the domains of the quotient, the remainder, the weierstrass polynomial and the weierstrass unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceQN6/article.tex --lean tests/GapDeviceQN6/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceQN6.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceQN6 "article.tex" "fnv1a64:446dea6cabb44b87" with GapDeviceQN6.vocabulary
