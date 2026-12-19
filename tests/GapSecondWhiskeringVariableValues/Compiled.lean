import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ternary whiskering in the second variable.
Regenerate the pin with

    lake exe leanify prepare tests/GapSecondWhiskeringVariableValues/article.tex --lean tests/GapSecondWhiskeringVariableValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSecondWhiskeringVariableValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSecondWhiskeringVariableValues "article.tex" "fnv1a64:065c961314545701" with GapSecondWhiskeringVariableValues.vocabulary
