import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Arrows of formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductArrows/article.tex --lean tests/GapFormalCoproductArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductArrows "article.tex" "fnv1a64:a215a22e4a2554f9" with GapFormalCoproductArrows.vocabulary
