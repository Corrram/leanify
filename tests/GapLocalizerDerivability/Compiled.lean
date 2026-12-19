import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Deriving a functor through a localizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizerDerivability/article.tex --lean tests/GapLocalizerDerivability/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizerDerivability.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizerDerivability "article.tex" "fnv1a64:77b676b27bc9a0b3" with GapLocalizerDerivability.vocabulary
