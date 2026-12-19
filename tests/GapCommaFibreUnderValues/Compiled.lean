import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The arrow in a comma category under a fixed index.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaFibreUnderValues/article.tex --lean tests/GapCommaFibreUnderValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaFibreUnderValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaFibreUnderValues "article.tex" "fnv1a64:9962fac4d5b60130" with GapCommaFibreUnderValues.vocabulary
