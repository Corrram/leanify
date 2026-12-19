import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a reindexed sequence morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapReindexedArrowSequenceMaps/article.tex --lean tests/GapReindexedArrowSequenceMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReindexedArrowSequenceMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReindexedArrowSequenceMaps "article.tex" "fnv1a64:9c165f5adfec66b3" with GapReindexedArrowSequenceMaps.vocabulary
