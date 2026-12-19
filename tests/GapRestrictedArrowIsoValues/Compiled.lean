import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of a restricted arrow isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedArrowIsoValues/article.tex --lean tests/GapRestrictedArrowIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedArrowIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedArrowIsoValues "article.tex" "fnv1a64:d38ff627d2aaffc1" with GapRestrictedArrowIsoValues.vocabulary
