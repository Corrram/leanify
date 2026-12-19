import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representable sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaSectionComparisons/article.tex --lean tests/GapYonedaSectionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaSectionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaSectionComparisons "article.tex" "fnv1a64:18cc990ac98b3447" with GapYonedaSectionComparisons.vocabulary
