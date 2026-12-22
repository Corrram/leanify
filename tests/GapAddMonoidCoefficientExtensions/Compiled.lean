import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of additive monoid algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddMonoidCoefficientExtensions/article.tex --lean tests/GapAddMonoidCoefficientExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddMonoidCoefficientExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddMonoidCoefficientExtensions "article.tex" "fnv1a64:cc1e8273dfae9215" with GapAddMonoidCoefficientExtensions.vocabulary
