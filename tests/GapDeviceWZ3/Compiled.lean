import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger said through the map device and as values and predicates (wave 1 of full Mathlib support, checkpoint 2, 2026-12-09): clearing denominators, finite and infinite places, eventually constant monotone sequences, generalized eigenvectors and the index of the maximal generalized eigenspace, ring homomorphisms bounded relative to two functions, the operator norm of a bounded group homomorphism, self-adjoint and skew-adjoint maps for a bilinear form, isometrically equivalent forms, the adjoint for a nondegenerate form, the least and greatest fixed points above and below a point, Bernstein approximations, the one-sided convolution integral, existence of discrete convolutions, norms induced by a seminorm, the modular character, the matrix of an endomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceWZ3/article.tex --lean tests/GapDeviceWZ3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceWZ3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceWZ3 "article.tex" "fnv1a64:6b6b2049390aeab3" with GapDeviceWZ3.vocabulary
