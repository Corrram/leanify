import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflection in the projective addition formula.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveAddOrdinateFormulas/article.tex --lean tests/GapProjectiveAddOrdinateFormulas/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveAddOrdinateFormulas.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveAddOrdinateFormulas "article.tex" "fnv1a64:59b7530e9c875c6e" with GapProjectiveAddOrdinateFormulas.vocabulary
