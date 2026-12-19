import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Two dualities for internal monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidDualities/article.tex --lean tests/GapMonoidDualities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidDualities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidDualities "article.tex" "fnv1a64:901a63a392197701" with GapMonoidDualities.vocabulary
