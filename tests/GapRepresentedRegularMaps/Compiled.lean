import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Regular and free generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentedRegularMaps/article.tex --lean tests/GapRepresentedRegularMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentedRegularMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentedRegularMaps "article.tex" "fnv1a64:a2d2564a0160d849" with GapRepresentedRegularMaps.vocabulary
