import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base map of a wide pullback lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapWidePullbackBaseRecovery/article.tex --lean tests/GapWidePullbackBaseRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWidePullbackBaseRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWidePullbackBaseRecovery "article.tex" "fnv1a64:a8289d55449b9d75" with GapWidePullbackBaseRecovery.vocabulary
