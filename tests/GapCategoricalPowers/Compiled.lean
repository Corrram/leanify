import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Powers and copowers.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalPowers/article.tex --lean tests/GapCategoricalPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalPowers "article.tex" "fnv1a64:45a2303371f5c268" with GapCategoricalPowers.vocabulary
