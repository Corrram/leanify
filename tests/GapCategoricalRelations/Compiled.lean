import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Structure maps of internal relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalRelations/article.tex --lean tests/GapCategoricalRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalRelations "article.tex" "fnv1a64:bc43164e66d82e8a" with GapCategoricalRelations.vocabulary
