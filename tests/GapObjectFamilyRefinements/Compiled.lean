import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of families under presheaf morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectFamilyRefinements/article.tex --lean tests/GapObjectFamilyRefinements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectFamilyRefinements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectFamilyRefinements "article.tex" "fnv1a64:77015c60ea62ac5d" with GapObjectFamilyRefinements.vocabulary
