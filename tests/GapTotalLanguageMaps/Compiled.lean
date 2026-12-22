import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Total isomorphisms and elementary substructures.
Regenerate the pin with

    lake exe leanify prepare tests/GapTotalLanguageMaps/article.tex --lean tests/GapTotalLanguageMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTotalLanguageMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTotalLanguageMaps "article.tex" "fnv1a64:f9259adf2f19d5da" with GapTotalLanguageMaps.vocabulary
