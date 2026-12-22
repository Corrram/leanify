import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformation associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongPseudofunctorAssociatorValues/article.tex --lean tests/GapStrongPseudofunctorAssociatorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongPseudofunctorAssociatorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongPseudofunctorAssociatorValues "article.tex" "fnv1a64:7f041ec7dd3d18a1" with GapStrongPseudofunctorAssociatorValues.vocabulary
