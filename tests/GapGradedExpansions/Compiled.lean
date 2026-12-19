import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fourier expansion of homogeneous modular forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedExpansions/article.tex --lean tests/GapGradedExpansions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedExpansions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedExpansions "article.tex" "fnv1a64:acdb6adb6240cbaa" with GapGradedExpansions.vocabulary
