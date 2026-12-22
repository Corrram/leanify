import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The support of an ideal sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalSupportTests/article.tex --lean tests/GapLocalSupportTests/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalSupportTests.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalSupportTests "article.tex" "fnv1a64:5dd154b390264835" with GapLocalSupportTests.vocabulary
