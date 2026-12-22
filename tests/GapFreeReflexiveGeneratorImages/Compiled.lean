import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The generating arrows of a free reflexive category.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeReflexiveGeneratorImages/article.tex --lean tests/GapFreeReflexiveGeneratorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeReflexiveGeneratorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeReflexiveGeneratorImages "article.tex" "fnv1a64:bab26c97f5563a2e" with GapFreeReflexiveGeneratorImages.vocabulary
