import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction on right extensions under postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionPostadjunctionValues/article.tex --lean tests/GapRightExtensionPostadjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionPostadjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionPostadjunctionValues "article.tex" "fnv1a64:6c9b0d035e636663" with GapRightExtensionPostadjunctionValues.vocabulary
