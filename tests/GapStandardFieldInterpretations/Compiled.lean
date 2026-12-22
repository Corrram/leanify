import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The standard interpretation of the field axioms.
Regenerate the pin with

    lake exe leanify prepare tests/GapStandardFieldInterpretations/article.tex --lean tests/GapStandardFieldInterpretations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStandardFieldInterpretations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStandardFieldInterpretations "article.tex" "fnv1a64:3618e855a3ba3712" with GapStandardFieldInterpretations.vocabulary
