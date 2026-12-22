import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit after transporting a monoidal structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedMonoidalUnits/article.tex --lean tests/GapTransportedMonoidalUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedMonoidalUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedMonoidalUnits "article.tex" "fnv1a64:c79345a1b9ede0f1" with GapTransportedMonoidalUnits.vocabulary
