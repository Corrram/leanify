import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A morphism from the free Yoneda sheaf is determined by evaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeYonedaSheafRecovery/article.tex --lean tests/GapFreeYonedaSheafRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeYonedaSheafRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeYonedaSheafRecovery "article.tex" "fnv1a64:e929566592abe894" with GapFreeYonedaSheafRecovery.vocabulary
