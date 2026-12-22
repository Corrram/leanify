import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components and indices of diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredDiagrams/article.tex --lean tests/GapFilteredDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredDiagrams "article.tex" "fnv1a64:53f9dce9d620c439" with GapFilteredDiagrams.vocabulary
