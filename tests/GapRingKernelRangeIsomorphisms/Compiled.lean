import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first isomorphism theorem for ring homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingKernelRangeIsomorphisms/article.tex --lean tests/GapRingKernelRangeIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingKernelRangeIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingKernelRangeIsomorphisms "article.tex" "fnv1a64:83687703c887d7f7" with GapRingKernelRangeIsomorphisms.vocabulary
