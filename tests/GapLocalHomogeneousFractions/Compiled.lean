import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local fractions on a projective spectrum.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalHomogeneousFractions/article.tex --lean tests/GapLocalHomogeneousFractions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalHomogeneousFractions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalHomogeneousFractions "article.tex" "fnv1a64:1e56467c8bf075a4" with GapLocalHomogeneousFractions.vocabulary
