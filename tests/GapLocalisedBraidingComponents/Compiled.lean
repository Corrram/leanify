import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localising a braiding.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalisedBraidingComponents/article.tex --lean tests/GapLocalisedBraidingComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalisedBraidingComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalisedBraidingComponents "article.tex" "fnv1a64:4bd063713c0f46ad" with GapLocalisedBraidingComponents.vocabulary
