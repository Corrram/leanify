import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degree zero right derived comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveDegreeZeroComponents/article.tex --lean tests/GapInjectiveDegreeZeroComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveDegreeZeroComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveDegreeZeroComponents "article.tex" "fnv1a64:46a31b9f28bf90a3" with GapInjectiveDegreeZeroComponents.vocabulary
