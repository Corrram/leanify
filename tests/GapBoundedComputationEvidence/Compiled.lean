import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite evidence of partial computation.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedComputationEvidence/article.tex --lean tests/GapBoundedComputationEvidence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedComputationEvidence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedComputationEvidence "article.tex" "fnv1a64:19a436ed0150f4f6" with GapBoundedComputationEvidence.vocabulary
