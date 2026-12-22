import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presenting weighted cones.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedConePresentations/article.tex --lean tests/GapWeightedConePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedConePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedConePresentations "article.tex" "fnv1a64:b47526a9179084ed" with GapWeightedConePresentations.vocabulary
