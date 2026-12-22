import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection formula for a refinement of hypercovers.
Regenerate the pin with

    lake exe leanify prepare tests/GapRefinementMultiforkProjections/article.tex --lean tests/GapRefinementMultiforkProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRefinementMultiforkProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRefinementMultiforkProjections "article.tex" "fnv1a64:f94d1a1c9ffc2f79" with GapRefinementMultiforkProjections.vocabulary
