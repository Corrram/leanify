import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation on quotient representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentativeComputations/article.tex --lean tests/GapRepresentativeComputations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentativeComputations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentativeComputations "article.tex" "fnv1a64:67c6336eb64f7d5f" with GapRepresentativeComputations.vocabulary
