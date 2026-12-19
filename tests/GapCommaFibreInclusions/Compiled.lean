import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second projection after inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaFibreInclusions/article.tex --lean tests/GapCommaFibreInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaFibreInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaFibreInclusions "article.tex" "fnv1a64:6ddb77d84e6a1f3c" with GapCommaFibreInclusions.vocabulary
