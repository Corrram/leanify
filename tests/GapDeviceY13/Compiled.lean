import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations of wave 1 that need no device, the next ones by uses: maps of the abelian image and coimage, weak pullbacks, equalizers and kernels, codiagonals, chosen morphisms of a category; ergodic notions, independence of sets, essential infimum, inverted and negated measures, everywhere-positive sets, the Levy-Prokhorov distance.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceY13/article.tex --lean tests/GapDeviceY13/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceY13.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceY13 "article.tex" "fnv1a64:288d74f1d32895e5" with GapDeviceY13.vocabulary
