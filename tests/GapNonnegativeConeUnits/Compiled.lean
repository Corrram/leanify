import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The nonnegative cone of an ordered field.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonnegativeConeUnits/article.tex --lean tests/GapNonnegativeConeUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonnegativeConeUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonnegativeConeUnits "article.tex" "fnv1a64:7d7c2a84cbd9fd0f" with GapNonnegativeConeUnits.vocabulary
