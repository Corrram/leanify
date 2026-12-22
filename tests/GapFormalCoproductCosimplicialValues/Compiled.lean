import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a cosimplicial object of sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductCosimplicialValues/article.tex --lean tests/GapFormalCoproductCosimplicialValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductCosimplicialValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductCosimplicialValues "article.tex" "fnv1a64:9b40f7d8f3d47ab0" with GapFormalCoproductCosimplicialValues.vocabulary
