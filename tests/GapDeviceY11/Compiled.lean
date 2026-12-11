import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations of wave 1 that need no device, the next ones by uses: maps of the abelian image and coimage, weak pullbacks, equalizers and kernels, codiagonals, chosen morphisms of a category; ergodic notions, independence of sets, essential infimum, inverted and negated measures, everywhere-positive sets, the Levy-Prokhorov distance.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceY11/article.tex --lean tests/GapDeviceY11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceY11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceY11 "article.tex" "fnv1a64:660064ac4ced89e1" with GapDeviceY11.vocabulary
