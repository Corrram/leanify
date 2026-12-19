import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying comma morphism of a restricted arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderlyingRestrictedCommaArrows/article.tex --lean tests/GapUnderlyingRestrictedCommaArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderlyingRestrictedCommaArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderlyingRestrictedCommaArrows "article.tex" "fnv1a64:dc7ac91a1e1737d6" with GapUnderlyingRestrictedCommaArrows.vocabulary
