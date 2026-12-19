import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extremal types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypeExtremalArrows/article.tex --lean tests/GapTypeExtremalArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypeExtremalArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypeExtremalArrows "article.tex" "fnv1a64:6b92fe758d744c7a" with GapTypeExtremalArrows.vocabulary
