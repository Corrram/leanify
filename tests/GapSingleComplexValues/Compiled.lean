import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A complex supported in one degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleComplexValues/article.tex --lean tests/GapSingleComplexValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleComplexValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleComplexValues "article.tex" "fnv1a64:fd618fa664b7f524" with GapSingleComplexValues.vocabulary
