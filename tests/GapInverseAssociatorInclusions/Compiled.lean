import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse associator on the three summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseAssociatorInclusions/article.tex --lean tests/GapInverseAssociatorInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseAssociatorInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseAssociatorInclusions "article.tex" "fnv1a64:5417809b4a2c4dfc" with GapInverseAssociatorInclusions.vocabulary
