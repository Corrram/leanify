import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, 2026-12-10, batch QB checkpoint 1): predicates of prime ideals of algebras (etale, smooth, unramified, separable residue fields, Zariski main property), of submodules (associated primes, prime-cyclic quotients), Oka families of ideals, ideals of leading coefficients, annihilating and equalizing ideals, the valuative support, orthogonal and self-adjoint square matrices, the cocountable and kernel image filters, Haar measures normalized on a compact set with interior, and the subgroups of powers of a nonempty subset of a finite group.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceQB2/article.tex --lean tests/GapDeviceQB2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceQB2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceQB2 "article.tex" "fnv1a64:263ab5e9f42f4630" with GapDeviceQB2.vocabulary
