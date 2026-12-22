import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first isomorphism theorem for ring congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingKernelEquivalences/article.tex --lean tests/GapRingKernelEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingKernelEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingKernelEquivalences "article.tex" "fnv1a64:993b5cc7aa10b57b" with GapRingKernelEquivalences.vocabulary
