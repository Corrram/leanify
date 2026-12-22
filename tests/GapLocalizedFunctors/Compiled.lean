import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring functors through a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedFunctors/article.tex --lean tests/GapLocalizedFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedFunctors "article.tex" "fnv1a64:ae40cb14d590e7e1" with GapLocalizedFunctors.vocabulary
