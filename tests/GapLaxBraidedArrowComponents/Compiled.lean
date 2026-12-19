import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of morphisms of lax braided functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxBraidedArrowComponents/article.tex --lean tests/GapLaxBraidedArrowComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxBraidedArrowComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxBraidedArrowComponents "article.tex" "fnv1a64:df0c0632ef754e22" with GapLaxBraidedArrowComponents.vocabulary
