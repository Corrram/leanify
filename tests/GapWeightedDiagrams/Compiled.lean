import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Varying a weighted diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedDiagrams/article.tex --lean tests/GapWeightedDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedDiagrams "article.tex" "fnv1a64:455b6d6f204de3e9" with GapWeightedDiagrams.vocabulary
