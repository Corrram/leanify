import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bilinear maps of semimodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemimoduleBilinearMaps/article.tex --lean tests/GapSemimoduleBilinearMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemimoduleBilinearMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemimoduleBilinearMaps "article.tex" "fnv1a64:adb5701800845f40" with GapSemimoduleBilinearMaps.vocabulary
