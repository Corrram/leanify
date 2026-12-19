import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithful families of subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetFamilyInclusions/article.tex --lean tests/GapSetFamilyInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetFamilyInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetFamilyInclusions "article.tex" "fnv1a64:cd8b681c24009c8d" with GapSetFamilyInclusions.vocabulary
