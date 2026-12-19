import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology of homotopy equivalent complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyInducedHomology/article.tex --lean tests/GapHomotopyInducedHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyInducedHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyInducedHomology "article.tex" "fnv1a64:372abc887bef9bfd" with GapHomotopyInducedHomology.vocabulary
