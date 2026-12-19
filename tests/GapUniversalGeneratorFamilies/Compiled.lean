import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generator families with unique extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalGeneratorFamilies/article.tex --lean tests/GapUniversalGeneratorFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalGeneratorFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalGeneratorFamilies "article.tex" "fnv1a64:e16b236ec19adbf3" with GapUniversalGeneratorFamilies.vocabulary
