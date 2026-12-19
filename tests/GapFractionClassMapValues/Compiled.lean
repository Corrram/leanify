import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a class of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionClassMapValues/article.tex --lean tests/GapFractionClassMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionClassMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionClassMapValues "article.tex" "fnv1a64:0d526523f8ba053d" with GapFractionClassMapValues.vocabulary
