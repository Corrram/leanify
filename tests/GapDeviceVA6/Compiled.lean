import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quadratic maps of modules, said through the map (stage `devices`, 2026-12): the quadratic map of a bilinear map, the associated bilinear map, weighted sums of squares, and forms that are equivalent.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA6/article.tex --lean tests/GapDeviceVA6/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA6.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA6 "article.tex" "fnv1a64:0bda17033b555c2b" with GapDeviceVA6.vocabulary
