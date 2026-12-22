import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ordinary identification of induced morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedHomIdentificationValues/article.tex --lean tests/GapInducedHomIdentificationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedHomIdentificationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedHomIdentificationValues "article.tex" "fnv1a64:4756b1c6790d5b5a" with GapInducedHomIdentificationValues.vocabulary
