import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The hom equivalence of an enrichment sends an identity to the enriched unit.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedHomUnitEvaluation/article.tex --lean tests/GapEnrichedHomUnitEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedHomUnitEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedHomUnitEvaluation "article.tex" "fnv1a64:90a902dff51ef73e" with GapEnrichedHomUnitEvaluation.vocabulary
