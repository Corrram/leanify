import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inducing a monoidal structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedMonoidalUnits/article.tex --lean tests/GapInducedMonoidalUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedMonoidalUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedMonoidalUnits "article.tex" "fnv1a64:c1f53401bec6072b" with GapInducedMonoidalUnits.vocabulary
