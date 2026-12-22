import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local fractions on affine spectra.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalFractionModules/article.tex --lean tests/GapLocalFractionModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalFractionModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalFractionModules "article.tex" "fnv1a64:378130e0a7d318e4" with GapLocalFractionModules.vocabulary
