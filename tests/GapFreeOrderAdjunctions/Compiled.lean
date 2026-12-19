import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangle identities for free order constructions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeOrderAdjunctions/article.tex --lean tests/GapFreeOrderAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeOrderAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeOrderAdjunctions "article.tex" "fnv1a64:600ea9447628824b" with GapFreeOrderAdjunctions.vocabulary
