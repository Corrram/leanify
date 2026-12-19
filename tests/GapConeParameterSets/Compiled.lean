import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Parameter sets for the fundamental cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeParameterSets/article.tex --lean tests/GapConeParameterSets/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeParameterSets.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeParameterSets "article.tex" "fnv1a64:e49c22f561efb6b0" with GapConeParameterSets.vocabulary
