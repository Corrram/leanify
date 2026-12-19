import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying counit of a sheaf equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafCongruenceCounits/article.tex --lean tests/GapSheafCongruenceCounits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafCongruenceCounits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafCongruenceCounits "article.tex" "fnv1a64:45c1abb165b43d26" with GapSheafCongruenceCounits.vocabulary
