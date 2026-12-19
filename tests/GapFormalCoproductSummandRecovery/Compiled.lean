import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A map from a single summand into a formal coproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductSummandRecovery/article.tex --lean tests/GapFormalCoproductSummandRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductSummandRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductSummandRecovery "article.tex" "fnv1a64:9df51974ac6a6e5e" with GapFormalCoproductSummandRecovery.vocabulary
