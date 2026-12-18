import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie structures and compatible scalar actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapBracketChoices/article.tex --lean tests/GapBracketChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBracketChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBracketChoices "article.tex" "fnv1a64:f503a21c3edc848e" with GapBracketChoices.vocabulary
