import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Cech complex of a family of objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCechFormalCoproductComplexValues/article.tex --lean tests/GapCechFormalCoproductComplexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCechFormalCoproductComplexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCechFormalCoproductComplexValues "article.tex" "fnv1a64:7af8bac519fc99ea" with GapCechFormalCoproductComplexValues.vocabulary
