import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting an isomorphism of bimodule objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimoduleInverseComparisons/article.tex --lean tests/GapBimoduleInverseComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimoduleInverseComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimoduleInverseComparisons "article.tex" "fnv1a64:fe05a5de65cad5c1" with GapBimoduleInverseComparisons.vocabulary
