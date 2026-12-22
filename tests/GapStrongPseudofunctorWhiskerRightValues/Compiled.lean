import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformation right whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongPseudofunctorWhiskerRightValues/article.tex --lean tests/GapStrongPseudofunctorWhiskerRightValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongPseudofunctorWhiskerRightValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongPseudofunctorWhiskerRightValues "article.tex" "fnv1a64:a8160815a641086d" with GapStrongPseudofunctorWhiskerRightValues.vocabulary
