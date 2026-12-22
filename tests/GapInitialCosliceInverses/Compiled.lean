import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the initial coslice equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapInitialCosliceInverses/article.tex --lean tests/GapInitialCosliceInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInitialCosliceInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInitialCosliceInverses "article.tex" "fnv1a64:860b9bbf7702c268" with GapInitialCosliceInverses.vocabulary
