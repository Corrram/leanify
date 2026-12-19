import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First projection of the chosen binary product associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenBinaryAssociatorComponents/article.tex --lean tests/GapChosenBinaryAssociatorComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenBinaryAssociatorComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenBinaryAssociatorComponents "article.tex" "fnv1a64:f0de95399fd2943a" with GapChosenBinaryAssociatorComponents.vocabulary
