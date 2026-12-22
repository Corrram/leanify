import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the comparison between free paths and their composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreePathCompositionValues/article.tex --lean tests/GapFreePathCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreePathCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreePathCompositionValues "article.tex" "fnv1a64:90392c90783b69fc" with GapFreePathCompositionValues.vocabulary
