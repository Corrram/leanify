import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of monoid algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidCoefficientExtensions/article.tex --lean tests/GapMonoidCoefficientExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidCoefficientExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidCoefficientExtensions "article.tex" "fnv1a64:bf301e8dd85285a6" with GapMonoidCoefficientExtensions.vocabulary
