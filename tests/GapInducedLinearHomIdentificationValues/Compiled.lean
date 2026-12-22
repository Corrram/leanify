import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The linear identification of induced morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedLinearHomIdentificationValues/article.tex --lean tests/GapInducedLinearHomIdentificationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedLinearHomIdentificationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedLinearHomIdentificationValues "article.tex" "fnv1a64:8bf8c03cf675dbd3" with GapInducedLinearHomIdentificationValues.vocabulary
