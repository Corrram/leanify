import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The coordinates of a product indexed by an option type.
Regenerate the pin with

    lake exe leanify prepare tests/GapOptionIndexedProductValues/article.tex --lean tests/GapOptionIndexedProductValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOptionIndexedProductValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOptionIndexedProductValues "article.tex" "fnv1a64:003f80d40a6454b7" with GapOptionIndexedProductValues.vocabulary
