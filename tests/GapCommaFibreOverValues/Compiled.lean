import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow in a comma category over a fixed index.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaFibreOverValues/article.tex --lean tests/GapCommaFibreOverValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaFibreOverValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaFibreOverValues "article.tex" "fnv1a64:d20617c99bc81322" with GapCommaFibreOverValues.vocabulary
