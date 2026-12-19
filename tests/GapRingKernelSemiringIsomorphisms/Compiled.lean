import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first isomorphism theorem for ring homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingKernelSemiringIsomorphisms/article.tex --lean tests/GapRingKernelSemiringIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingKernelSemiringIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingKernelSemiringIsomorphisms "article.tex" "fnv1a64:a9972c36de792fbd" with GapRingKernelSemiringIsomorphisms.vocabulary
