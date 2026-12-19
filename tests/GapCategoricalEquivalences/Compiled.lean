import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units and counits of equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalEquivalences/article.tex --lean tests/GapCategoricalEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalEquivalences "article.tex" "fnv1a64:fad169d4064a0b82" with GapCategoricalEquivalences.vocabulary
