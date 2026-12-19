import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fiberwise colimit maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberwiseColimitComparisons/article.tex --lean tests/GapFiberwiseColimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberwiseColimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberwiseColimitComparisons "article.tex" "fnv1a64:6df04ab52b1a9775" with GapFiberwiseColimitComparisons.vocabulary
