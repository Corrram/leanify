import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sheafification under change of values.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafificationComparisonComponents/article.tex --lean tests/GapSheafificationComparisonComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafificationComparisonComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafificationComparisonComponents "article.tex" "fnv1a64:23a48da925b0a533" with GapSheafificationComparisonComponents.vocabulary
