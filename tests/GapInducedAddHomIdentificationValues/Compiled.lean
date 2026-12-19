import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The additive identification of induced morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedAddHomIdentificationValues/article.tex --lean tests/GapInducedAddHomIdentificationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedAddHomIdentificationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedAddHomIdentificationValues "article.tex" "fnv1a64:4e01b2f7409d08fc" with GapInducedAddHomIdentificationValues.vocabulary
