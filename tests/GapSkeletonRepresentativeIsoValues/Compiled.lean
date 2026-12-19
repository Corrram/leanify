import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport back from a skeleton representative.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkeletonRepresentativeIsoValues/article.tex --lean tests/GapSkeletonRepresentativeIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkeletonRepresentativeIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkeletonRepresentativeIsoValues "article.tex" "fnv1a64:f4abe326d4f54387" with GapSkeletonRepresentativeIsoValues.vocabulary
