import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections on a restricted index set.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSectionData/article.tex --lean tests/GapRestrictedSectionData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSectionData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSectionData "article.tex" "fnv1a64:7f3e9075b7eeed7f" with GapRestrictedSectionData.vocabulary
