import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie algebras from Cartan matrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartanSeries/article.tex --lean tests/GapCartanSeries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartanSeries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartanSeries "article.tex" "fnv1a64:fccc105af6b7716e" with GapCartanSeries.vocabulary
