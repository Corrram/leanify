import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity strong transformation on a lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongTransformationIdentityCells/article.tex --lean tests/GapStrongTransformationIdentityCells/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongTransformationIdentityCells.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongTransformationIdentityCells "article.tex" "fnv1a64:fc97da150cce3083" with GapStrongTransformationIdentityCells.vocabulary
