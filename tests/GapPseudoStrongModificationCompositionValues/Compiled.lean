import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The vertical composition of modifications between strong transformations of pseudofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoStrongModificationCompositionValues/article.tex --lean tests/GapPseudoStrongModificationCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoStrongModificationCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoStrongModificationCompositionValues "article.tex" "fnv1a64:0258d17ba9306f7b" with GapPseudoStrongModificationCompositionValues.vocabulary
