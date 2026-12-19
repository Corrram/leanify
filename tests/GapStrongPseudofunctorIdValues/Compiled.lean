import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformation identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongPseudofunctorIdValues/article.tex --lean tests/GapStrongPseudofunctorIdValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongPseudofunctorIdValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongPseudofunctorIdValues "article.tex" "fnv1a64:43e9aa7c06b05cc6" with GapStrongPseudofunctorIdValues.vocabulary
