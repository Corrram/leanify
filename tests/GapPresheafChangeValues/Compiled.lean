import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating changes of presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafChangeValues/article.tex --lean tests/GapPresheafChangeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafChangeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafChangeValues "article.tex" "fnv1a64:7f4080dac727e84e" with GapPresheafChangeValues.vocabulary
