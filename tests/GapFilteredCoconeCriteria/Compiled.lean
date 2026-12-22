import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing colimits by representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredCoconeCriteria/article.tex --lean tests/GapFilteredCoconeCriteria/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredCoconeCriteria.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredCoconeCriteria "article.tex" "fnv1a64:8c20530c69f5843a" with GapFilteredCoconeCriteria.vocabulary
