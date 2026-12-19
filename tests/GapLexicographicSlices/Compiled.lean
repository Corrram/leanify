import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Slices of a lexicographic relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapLexicographicSlices/article.tex --lean tests/GapLexicographicSlices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLexicographicSlices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLexicographicSlices "article.tex" "fnv1a64:84e318070786ca6e" with GapLexicographicSlices.vocabulary
