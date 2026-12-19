import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arithmetic Frobenius at a prime.
Regenerate the pin with

    lake exe leanify prepare tests/GapFrobeniusLocalMaps/article.tex --lean tests/GapFrobeniusLocalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFrobeniusLocalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFrobeniusLocalMaps "article.tex" "fnv1a64:cf809ac14da854e3" with GapFrobeniusLocalMaps.vocabulary
