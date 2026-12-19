import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting the localized associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedMonoidalassociatorValues/article.tex --lean tests/GapLocalizedMonoidalassociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedMonoidalassociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedMonoidalassociatorValues "article.tex" "fnv1a64:f97cacf3607977cb" with GapLocalizedMonoidalassociatorValues.vocabulary
