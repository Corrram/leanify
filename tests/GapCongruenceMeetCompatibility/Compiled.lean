import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Taking meets respects a lattice congruence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruenceMeetCompatibility/article.tex --lean tests/GapCongruenceMeetCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruenceMeetCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruenceMeetCompatibility "article.tex" "fnv1a64:e8b7d1b49ffebff3" with GapCongruenceMeetCompatibility.vocabulary
