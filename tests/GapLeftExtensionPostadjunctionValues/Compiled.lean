import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunction on left extensions under postcomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionPostadjunctionValues/article.tex --lean tests/GapLeftExtensionPostadjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionPostadjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionPostadjunctionValues "article.tex" "fnv1a64:80715d5e748cf67c" with GapLeftExtensionPostadjunctionValues.vocabulary
