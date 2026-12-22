import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a cocone morphism in comma form.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeCommaArrows/article.tex --lean tests/GapCoconeCommaArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeCommaArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeCommaArrows "article.tex" "fnv1a64:59e6033cc185503e" with GapCoconeCommaArrows.vocabulary
