import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unique map out of the identity of a coslice category.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialCosliceIdentityValues/article.tex --lean tests/GapInitialCosliceIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialCosliceIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialCosliceIdentityValues "article.tex" "fnv1a64:0812dff92636023f" with GapInitialCosliceIdentityValues.vocabulary
