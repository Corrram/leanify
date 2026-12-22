import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivariant inclusion of finite subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSubsetInclusions/article.tex --lean tests/GapFiniteSubsetInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSubsetInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSubsetInclusions "article.tex" "fnv1a64:c86e68d40022913b" with GapFiniteSubsetInclusions.vocabulary
