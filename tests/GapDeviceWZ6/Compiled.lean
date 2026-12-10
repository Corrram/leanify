import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger said through the map device (wave 1 of full Mathlib support, checkpoint 3, 2026-12-10): bilinear forms and pairings as families of maps (symmetric, reflexive, alternating, nondegenerate, left- and right-separating, positive semidefinite and coercive forms, orthogonal elements, families and maps, adjoint pairs, the orthogonal complement), multilinear and alternating maps of families (the alternatization, the operator norm of a continuous multilinear map), quadratic forms (anisotropic, positive definite, orthogonal elements, equivalent forms, the radical, the associated bilinear form), and the domain of the one-sided convolution integral.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceWZ6/article.tex --lean tests/GapDeviceWZ6/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceWZ6.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceWZ6 "article.tex" "fnv1a64:c3deb80ffccd05a7" with GapDeviceWZ6.vocabulary
