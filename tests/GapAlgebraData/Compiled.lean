import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Congruence classes and power bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraData/article.tex --lean tests/GapAlgebraData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraData "article.tex" "fnv1a64:57114fa399f17d9a" with GapAlgebraData.vocabulary
