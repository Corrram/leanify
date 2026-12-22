import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extensions of finite indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapInductiveIndexArithmetic/article.tex --lean tests/GapInductiveIndexArithmetic/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInductiveIndexArithmetic.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInductiveIndexArithmetic "article.tex" "fnv1a64:61862e7c51233bbb" with GapInductiveIndexArithmetic.vocabulary
