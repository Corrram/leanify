import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coforks of effective epimorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveEpimorphismCoforks/article.tex --lean tests/GapEffectiveEpimorphismCoforks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveEpimorphismCoforks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveEpimorphismCoforks "article.tex" "fnv1a64:39a7fde2a8ebb4da" with GapEffectiveEpimorphismCoforks.vocabulary
