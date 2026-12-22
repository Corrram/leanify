import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ternary whiskering in the third variable.
Regenerate the pin with

    lake exe leanify prepare tests/GapThirdWhiskeringVariableValues/article.tex --lean tests/GapThirdWhiskeringVariableValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapThirdWhiskeringVariableValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapThirdWhiskeringVariableValues "article.tex" "fnv1a64:37f2e6bbfcb70eca" with GapThirdWhiskeringVariableValues.vocabulary
