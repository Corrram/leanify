import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iterating lower truncation at ordered extended integer bounds.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedTruncationGEToGEGE/article.tex --lean tests/GapExtendedTruncationGEToGEGE/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedTruncationGEToGEGE.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedTruncationGEToGEGE "article.tex" "fnv1a64:563391d43ad99019" with GapExtendedTruncationGEToGEGE.vocabulary
