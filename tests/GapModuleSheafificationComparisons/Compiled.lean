import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting scalars after sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafificationComparisons/article.tex --lean tests/GapModuleSheafificationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafificationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafificationComparisons "article.tex" "fnv1a64:94777d068c43de30" with GapModuleSheafificationComparisons.vocabulary
