import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity and composition comparisons on covers.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverPullbackCoherenceComponents/article.tex --lean tests/GapCoverPullbackCoherenceComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverPullbackCoherenceComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverPullbackCoherenceComponents "article.tex" "fnv1a64:04538c5c8ca08c99" with GapCoverPullbackCoherenceComponents.vocabulary
