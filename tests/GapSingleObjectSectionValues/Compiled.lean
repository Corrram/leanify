import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fixed point associated to a section of a monoid action.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectSectionValues/article.tex --lean tests/GapSingleObjectSectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectSectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectSectionValues "article.tex" "fnv1a64:c22d886e2ac7f137" with GapSingleObjectSectionValues.vocabulary
