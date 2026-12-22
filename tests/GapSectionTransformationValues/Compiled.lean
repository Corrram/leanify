import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the natural transformation determined by a section.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionTransformationValues/article.tex --lean tests/GapSectionTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionTransformationValues "article.tex" "fnv1a64:12f1fce2de2b6799" with GapSectionTransformationValues.vocabulary
