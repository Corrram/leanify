import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transformations of pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoTransformations/article.tex --lean tests/GapPseudoTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoTransformations "article.tex" "fnv1a64:d240c8f200bcdf39" with GapPseudoTransformations.vocabulary
