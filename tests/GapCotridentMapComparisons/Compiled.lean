import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps between cotridents.
Regenerate the pin with

    lake exe leanify prepare tests/GapCotridentMapComparisons/article.tex --lean tests/GapCotridentMapComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCotridentMapComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCotridentMapComparisons "article.tex" "fnv1a64:f389dfa008a78e44" with GapCotridentMapComparisons.vocabulary
