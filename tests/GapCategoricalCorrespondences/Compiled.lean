import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical correspondences for sets and categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalCorrespondences/article.tex --lean tests/GapCategoricalCorrespondences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalCorrespondences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalCorrespondences "article.tex" "fnv1a64:f247c9cf6e898e59" with GapCategoricalCorrespondences.vocabulary
