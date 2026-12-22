import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free semigroups and delayed computations.
Regenerate the pin with

    lake exe leanify prepare tests/GapWordData/article.tex --lean tests/GapWordData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWordData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWordData "article.tex" "fnv1a64:b915bb4cfd7aa91c" with GapWordData.vocabulary
