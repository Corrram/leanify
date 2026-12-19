import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping to a limit and from a colimit.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalHomComparisons/article.tex --lean tests/GapUniversalHomComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalHomComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalHomComparisons "article.tex" "fnv1a64:da22a49ea6906210" with GapUniversalHomComparisons.vocabulary
