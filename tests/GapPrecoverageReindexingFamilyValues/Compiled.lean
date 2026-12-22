import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying family of a covering reindexing.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrecoverageReindexingFamilyValues/article.tex --lean tests/GapPrecoverageReindexingFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrecoverageReindexingFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrecoverageReindexingFamilyValues "article.tex" "fnv1a64:d812adde9074972e" with GapPrecoverageReindexingFamilyValues.vocabulary
