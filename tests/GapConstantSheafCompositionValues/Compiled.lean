import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invertibility of the comparison between formation of constant sheaves and composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantSheafCompositionValues/article.tex --lean tests/GapConstantSheafCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantSheafCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantSheafCompositionValues "article.tex" "fnv1a64:2462db6f7f4a167a" with GapConstantSheafCompositionValues.vocabulary
