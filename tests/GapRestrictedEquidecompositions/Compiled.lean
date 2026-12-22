import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting equidecompositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedEquidecompositions/article.tex --lean tests/GapRestrictedEquidecompositions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedEquidecompositions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedEquidecompositions "article.tex" "fnv1a64:ce621a30fe070dcf" with GapRestrictedEquidecompositions.vocabulary
