import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normal words and matrix groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupWords/article.tex --lean tests/GapGroupWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupWords "article.tex" "fnv1a64:efe9f62476d5e312" with GapGroupWords.vocabulary
