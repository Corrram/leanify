import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first component map in a common filtered presentation of two parallel arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredPairComponent/article.tex --lean tests/GapFilteredPairComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredPairComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredPairComponent "article.tex" "fnv1a64:6b65ad8571aa1e94" with GapFilteredPairComponent.vocabulary
