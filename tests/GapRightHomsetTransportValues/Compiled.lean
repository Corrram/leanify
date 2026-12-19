import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting the target of a hom set along a natural isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightHomsetTransportValues/article.tex --lean tests/GapRightHomsetTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightHomsetTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightHomsetTransportValues "article.tex" "fnv1a64:382f0dc344068bc2" with GapRightHomsetTransportValues.vocabulary
