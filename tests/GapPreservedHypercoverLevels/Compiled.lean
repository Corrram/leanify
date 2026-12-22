import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A preserved hypercover covers at level zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservedHypercoverLevels/article.tex --lean tests/GapPreservedHypercoverLevels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservedHypercoverLevels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservedHypercoverLevels "article.tex" "fnv1a64:94b44efaf3ecd6b3" with GapPreservedHypercoverLevels.vocabulary
