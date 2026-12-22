import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing a strictly unitary lax functor with the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitaryLaxUnitValues/article.tex --lean tests/GapUnitaryLaxUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitaryLaxUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitaryLaxUnitValues "article.tex" "fnv1a64:5ea78d2ab4da1446" with GapUnitaryLaxUnitValues.vocabulary
