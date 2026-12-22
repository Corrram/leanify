import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit component of iterated idempotent completion.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedKaroubiCounitComponents/article.tex --lean tests/GapIteratedKaroubiCounitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedKaroubiCounitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedKaroubiCounitComponents "article.tex" "fnv1a64:371eeaf9be88aa23" with GapIteratedKaroubiCounitComponents.vocabulary
