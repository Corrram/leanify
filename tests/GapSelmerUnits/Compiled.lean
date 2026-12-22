import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit classes in Selmer groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapSelmerUnits/article.tex --lean tests/GapSelmerUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSelmerUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSelmerUnits "article.tex" "fnv1a64:0588e05a2bdf8996" with GapSelmerUnits.vocabulary
