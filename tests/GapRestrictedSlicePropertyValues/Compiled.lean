import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weakening the defining conditions on a slice category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSlicePropertyValues/article.tex --lean tests/GapRestrictedSlicePropertyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSlicePropertyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSlicePropertyValues "article.tex" "fnv1a64:c8f6d42440e88dbd" with GapRestrictedSlicePropertyValues.vocabulary
