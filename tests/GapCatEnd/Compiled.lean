import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms and automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatEnd/article.tex --lean tests/GapCatEnd/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatEnd.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatEnd "article.tex" "fnv1a64:9756d1afdd2b3bdd" with GapCatEnd.vocabulary
