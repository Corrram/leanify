import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Level zero of a refinement isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRefinementIsomorphismValues/article.tex --lean tests/GapRefinementIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRefinementIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRefinementIsomorphismValues "article.tex" "fnv1a64:04a0ed035997dd55" with GapRefinementIsomorphismValues.vocabulary
