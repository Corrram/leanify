import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, 2026-12-09, batch QN checkpoint 2): substructures of the whole type (frattini subgroups, squares, even elements, sums of squares, complete integral closures, algebraic elements), of a number, a point or a subset (primary components, torsion by an integer, corners, stabilizer and fixing submonoids, additive focal subgroups), predicates of substructures, and Weierstrass division and factorization of power series.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceQN4/article.tex --lean tests/GapDeviceQN4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceQN4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceQN4 "article.tex" "fnv1a64:739252c19b9c6dd9" with GapDeviceQN4.vocabulary
