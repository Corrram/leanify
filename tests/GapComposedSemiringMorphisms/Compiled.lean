import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of semiring morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposedSemiringMorphisms/article.tex --lean tests/GapComposedSemiringMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposedSemiringMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposedSemiringMorphisms "article.tex" "fnv1a64:6279746b55896c12" with GapComposedSemiringMorphisms.vocabulary
