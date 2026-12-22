import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sums from coefficients.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidCoefficientAssemblies/article.tex --lean tests/GapMonoidCoefficientAssemblies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidCoefficientAssemblies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidCoefficientAssemblies "article.tex" "fnv1a64:165be56e0b152fdf" with GapMonoidCoefficientAssemblies.vocabulary
