import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cokernel generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresentedCokernelValues/article.tex --lean tests/GapPresentedCokernelValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresentedCokernelValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresentedCokernelValues "article.tex" "fnv1a64:0ef5d5ea152f2731" with GapPresentedCokernelValues.vocabulary
