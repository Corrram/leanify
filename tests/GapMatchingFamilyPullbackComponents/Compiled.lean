import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a matching family after pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatchingFamilyPullbackComponents/article.tex --lean tests/GapMatchingFamilyPullbackComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatchingFamilyPullbackComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatchingFamilyPullbackComponents "article.tex" "fnv1a64:2011417c1fb58a1c" with GapMatchingFamilyPullbackComponents.vocabulary
