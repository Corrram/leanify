import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality of the free groupoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidFunctoriality/article.tex --lean tests/GapFreeGroupoidFunctoriality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidFunctoriality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidFunctoriality "article.tex" "fnv1a64:8dead9556152ee2d" with GapFreeGroupoidFunctoriality.vocabulary
