import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an invertible arrow from the reversed isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseIsomorphismValues/article.tex --lean tests/GapInverseIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseIsomorphismValues "article.tex" "fnv1a64:88ff7490d4fdcb2f" with GapInverseIsomorphismValues.vocabulary
