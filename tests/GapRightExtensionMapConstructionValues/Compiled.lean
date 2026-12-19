import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constructing a morphism between right extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtensionMapConstructionValues/article.tex --lean tests/GapRightExtensionMapConstructionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtensionMapConstructionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtensionMapConstructionValues "article.tex" "fnv1a64:a396a372f895714f" with GapRightExtensionMapConstructionValues.vocabulary
