import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lift of a natural isomorphism through a quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientNaturalIsoLiftValues/article.tex --lean tests/GapQuotientNaturalIsoLiftValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientNaturalIsoLiftValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientNaturalIsoLiftValues "article.tex" "fnv1a64:02f7f27d40043116" with GapQuotientNaturalIsoLiftValues.vocabulary
