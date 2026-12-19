import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering compatible maps of right lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftWhiskerMapValues/article.tex --lean tests/GapRightLiftWhiskerMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftWhiskerMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftWhiskerMapValues "article.tex" "fnv1a64:329e02e50d56026f" with GapRightLiftWhiskerMapValues.vocabulary
