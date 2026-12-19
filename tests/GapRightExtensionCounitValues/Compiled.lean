import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of right extension morphisms with counits.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionCounitValues/article.tex --lean tests/GapRightExtensionCounitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionCounitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionCounitValues "article.tex" "fnv1a64:b60eca7849402059" with GapRightExtensionCounitValues.vocabulary
