import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presheaf map underlying a slice sheaf morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafHomComparisonComponentValues/article.tex --lean tests/GapSheafHomComparisonComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafHomComparisonComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafHomComparisonComponentValues "article.tex" "fnv1a64:55fc6a32739213f8" with GapSheafHomComparisonComponentValues.vocabulary
