import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generating a substructure.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstOrderClosure/article.tex --lean tests/GapFirstOrderClosure/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstOrderClosure.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstOrderClosure "article.tex" "fnv1a64:130f6899bb6561dd" with GapFirstOrderClosure.vocabulary
