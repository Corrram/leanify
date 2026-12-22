import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences and functors on complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorialComplexMaps/article.tex --lean tests/GapFunctorialComplexMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorialComplexMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorialComplexMaps "article.tex" "fnv1a64:cf2016b6b342445c" with GapFunctorialComplexMaps.vocabulary
