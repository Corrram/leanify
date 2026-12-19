import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of ideals under surjections.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealImageChoices/article.tex --lean tests/GapIdealImageChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealImageChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealImageChoices "article.tex" "fnv1a64:12914b4585738096" with GapIdealImageChoices.vocabulary
