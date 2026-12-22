import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Counting by adjoining one element.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnumerationRecursionData/article.tex --lean tests/GapEnumerationRecursionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnumerationRecursionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnumerationRecursionData "article.tex" "fnv1a64:b5df3a6f1d0971b8" with GapEnumerationRecursionData.vocabulary
