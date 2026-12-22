import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproducts/article.tex --lean tests/GapFormalCoproducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproducts "article.tex" "fnv1a64:5416f6b907a4ec8c" with GapFormalCoproducts.vocabulary
