import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two factors of an arrow in a composite presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveBindFactorValues/article.tex --lean tests/GapPresieveBindFactorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveBindFactorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveBindFactorValues "article.tex" "fnv1a64:1d4410e84c9e13fa" with GapPresieveBindFactorValues.vocabulary
