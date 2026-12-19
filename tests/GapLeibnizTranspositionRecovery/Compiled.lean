import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposition between Leibniz pushouts and pullbacks.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeibnizTranspositionRecovery/article.tex --lean tests/GapLeibnizTranspositionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeibnizTranspositionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeibnizTranspositionRecovery "article.tex" "fnv1a64:4e5d7c6577a37d0d" with GapLeibnizTranspositionRecovery.vocabulary
