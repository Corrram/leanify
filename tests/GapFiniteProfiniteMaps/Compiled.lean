import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending maps out of finite profinite spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteProfiniteMaps/article.tex --lean tests/GapFiniteProfiniteMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteProfiniteMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteProfiniteMaps "article.tex" "fnv1a64:fd52458d49cd86b1" with GapFiniteProfiniteMaps.vocabulary
