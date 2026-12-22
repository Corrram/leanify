import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A ring with a root of a polynomial adjoined, said by the root (stage `devices`, 2026-12): the extension of a homomorphism, the comparison of two adjoined roots and the coefficients of an element; and the factor by which an automorphism of a locally compact group scales a Haar measure.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA9/article.tex --lean tests/GapDeviceVA9/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA9.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA9 "article.tex" "fnv1a64:6923b09c412f8a2d" with GapDeviceVA9.vocabulary
