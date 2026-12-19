import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the inverse bijection on objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectBijectionRecovery/article.tex --lean tests/GapObjectBijectionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectBijectionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectBijectionRecovery "article.tex" "fnv1a64:4284cfe0f770bcfd" with GapObjectBijectionRecovery.vocabulary
