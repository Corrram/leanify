import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms and units.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalDelooping/article.tex --lean tests/GapMonoidalDelooping/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalDelooping.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalDelooping "article.tex" "fnv1a64:33b937418f3c319e" with GapMonoidalDelooping.vocabulary
