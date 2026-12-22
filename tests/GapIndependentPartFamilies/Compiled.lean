import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Independent parts.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndependentPartFamilies/article.tex --lean tests/GapIndependentPartFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndependentPartFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndependentPartFamilies "article.tex" "fnv1a64:147aa6f78d3e9f8c" with GapIndependentPartFamilies.vocabulary
