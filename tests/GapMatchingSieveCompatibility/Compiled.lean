import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two compatibility conditions on a sieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatchingSieveCompatibility/article.tex --lean tests/GapMatchingSieveCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatchingSieveCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatchingSieveCompatibility "article.tex" "fnv1a64:72d0947ce2a3d0e8" with GapMatchingSieveCompatibility.vocabulary
