import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Strong transformation left whiskering.
Regenerate the pin with

    lake exe leanify prepare tests/GapStrongPseudofunctorWhiskerLeftValues/article.tex --lean tests/GapStrongPseudofunctorWhiskerLeftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStrongPseudofunctorWhiskerLeftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStrongPseudofunctorWhiskerLeftValues "article.tex" "fnv1a64:7ba0c06fdc1b2af8" with GapStrongPseudofunctorWhiskerLeftValues.vocabulary
