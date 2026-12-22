import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inclusion of normal tensor words.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeTensorWordInclusions/article.tex --lean tests/GapFreeTensorWordInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeTensorWordInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeTensorWordInclusions "article.tex" "fnv1a64:ae6e0797017716bf" with GapFreeTensorWordInclusions.vocabulary
