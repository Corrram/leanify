import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through the kernel of the cokernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianImageFactorValues/article.tex --lean tests/GapAbelianImageFactorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianImageFactorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianImageFactorValues "article.tex" "fnv1a64:ed90bc1ee09b5b1d" with GapAbelianImageFactorValues.vocabulary
