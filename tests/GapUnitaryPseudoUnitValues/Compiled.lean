import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing a strictly unitary pseudofunctor with the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitaryPseudoUnitValues/article.tex --lean tests/GapUnitaryPseudoUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitaryPseudoUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitaryPseudoUnitValues "article.tex" "fnv1a64:b013f135a9ee069d" with GapUnitaryPseudoUnitValues.vocabulary
