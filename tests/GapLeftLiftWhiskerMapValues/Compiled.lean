import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering compatible maps of left lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftWhiskerMapValues/article.tex --lean tests/GapLeftLiftWhiskerMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftWhiskerMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftWhiskerMapValues "article.tex" "fnv1a64:fb2b649a5064ee72" with GapLeftLiftWhiskerMapValues.vocabulary
