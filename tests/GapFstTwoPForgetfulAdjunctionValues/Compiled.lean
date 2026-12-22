import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the first distinct point forgetful adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapFstTwoPForgetfulAdjunctionValues/article.tex --lean tests/GapFstTwoPForgetfulAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFstTwoPForgetfulAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFstTwoPForgetfulAdjunctionValues "article.tex" "fnv1a64:aa5f831ad5cc93da" with GapFstTwoPForgetfulAdjunctionValues.vocabulary
