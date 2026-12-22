import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Full subcategories of fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberProperties/article.tex --lean tests/GapFiberProperties/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberProperties.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberProperties "article.tex" "fnv1a64:d6f1a66de0eda916" with GapFiberProperties.vocabulary
