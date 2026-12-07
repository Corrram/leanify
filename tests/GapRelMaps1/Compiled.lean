import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sets with a relation, semiconjugation, commuting maps, hemicontinuous set-valued maps, translations of actions, two maps from one type.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelMaps1/article.tex --lean tests/GapRelMaps1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelMaps1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelMaps1 "article.tex" "fnv1a64:02139bf5db14dfeb" with GapRelMaps1.vocabulary
