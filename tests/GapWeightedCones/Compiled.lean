import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dinaturality and weighted limits.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedCones/article.tex --lean tests/GapWeightedCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedCones "article.tex" "fnv1a64:a8cb47926034718c" with GapWeightedCones.vocabulary
