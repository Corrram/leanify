import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite in a strong image factorization.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongImageCompositeValues/article.tex --lean tests/GapStrongImageCompositeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongImageCompositeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongImageCompositeValues "article.tex" "fnv1a64:4a5e57dcef2e41ba" with GapStrongImageCompositeValues.vocabulary
