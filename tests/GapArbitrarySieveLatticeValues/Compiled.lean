import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Suprema and infima of sieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapArbitrarySieveLatticeValues/article.tex --lean tests/GapArbitrarySieveLatticeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArbitrarySieveLatticeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArbitrarySieveLatticeValues "article.tex" "fnv1a64:440d737028b28826" with GapArbitrarySieveLatticeValues.vocabulary
