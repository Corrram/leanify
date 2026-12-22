import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The colimit step of a transfinite iteration.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallObjectIsColimitValues/article.tex --lean tests/GapSmallObjectIsColimitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallObjectIsColimitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallObjectIsColimitValues "article.tex" "fnv1a64:b0b9300b1043236c" with GapSmallObjectIsColimitValues.vocabulary
