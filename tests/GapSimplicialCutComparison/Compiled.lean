import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A family of cuts in a finite ordinal with a chosen cut and vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialCutComparison/article.tex --lean tests/GapSimplicialCutComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialCutComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialCutComparison "article.tex" "fnv1a64:710f2337184bd10a" with GapSimplicialCutComparison.vocabulary
