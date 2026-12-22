import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translations as permutations and units.
Regenerate the pin with

    lake exe leanify prepare tests/GapPermutationRepresentationValues/article.tex --lean tests/GapPermutationRepresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPermutationRepresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPermutationRepresentationValues "article.tex" "fnv1a64:3207ad8d01caccc4" with GapPermutationRepresentationValues.vocabulary
