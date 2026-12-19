import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cofan and coproduct presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductComparisons/article.tex --lean tests/GapFormalCoproductComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductComparisons "article.tex" "fnv1a64:f9113dd7f5cc5c0c" with GapFormalCoproductComparisons.vocabulary
