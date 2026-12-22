import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a cone morphism in comma form.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeCommaArrows/article.tex --lean tests/GapConeCommaArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeCommaArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeCommaArrows "article.tex" "fnv1a64:5f77f1c472c14d47" with GapConeCommaArrows.vocabulary
