import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interpreting maps of ordered sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderMapConversions/article.tex --lean tests/GapOrderMapConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderMapConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderMapConversions "article.tex" "fnv1a64:8175100107477aef" with GapOrderMapConversions.vocabulary
