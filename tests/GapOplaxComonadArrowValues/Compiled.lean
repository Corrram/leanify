import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A comonad as an oplax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxComonadArrowValues/article.tex --lean tests/GapOplaxComonadArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxComonadArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxComonadArrowValues "article.tex" "fnv1a64:a862c0b36b812def" with GapOplaxComonadArrowValues.vocabulary
