import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations and overlap maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverRelations/article.tex --lean tests/GapCoverRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverRelations "article.tex" "fnv1a64:db144d1eb0538ff2" with GapCoverRelations.vocabulary
