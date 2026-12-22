import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity composition in the pairwise diagram category.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairwiseIdentityCompositionValues/article.tex --lean tests/GapPairwiseIdentityCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairwiseIdentityCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairwiseIdentityCompositionValues "article.tex" "fnv1a64:27885ae1facd42c5" with GapPairwiseIdentityCompositionValues.vocabulary
