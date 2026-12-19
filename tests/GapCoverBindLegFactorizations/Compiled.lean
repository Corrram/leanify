import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The factorization of an arrow in a composite cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverBindLegFactorizations/article.tex --lean tests/GapCoverBindLegFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverBindLegFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverBindLegFactorizations "article.tex" "fnv1a64:886c4c530868c776" with GapCoverBindLegFactorizations.vocabulary
