import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prime ideals of the integers and rational completions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralPrimeCorrespondence/article.tex --lean tests/GapIntegralPrimeCorrespondence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralPrimeCorrespondence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralPrimeCorrespondence "article.tex" "fnv1a64:13c692acea0191e7" with GapIntegralPrimeCorrespondence.vocabulary
