import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a connected cone by projection.
Regenerate the pin with

    lake exe leanify prepare tests/GapConnectedCostructuredConeRecovery/article.tex --lean tests/GapConnectedCostructuredConeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConnectedCostructuredConeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConnectedCostructuredConeRecovery "article.tex" "fnv1a64:79f5e5497b3c4c9c" with GapConnectedCostructuredConeRecovery.vocabulary
