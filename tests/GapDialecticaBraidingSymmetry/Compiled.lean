import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Symmetry of the Dialectica braiding.
Regenerate the pin with

    lake exe leanify prepare tests/GapDialecticaBraidingSymmetry/article.tex --lean tests/GapDialecticaBraidingSymmetry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDialecticaBraidingSymmetry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDialecticaBraidingSymmetry "article.tex" "fnv1a64:e0f5ce90230149dd" with GapDialecticaBraidingSymmetry.vocabulary
