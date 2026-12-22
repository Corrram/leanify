import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of monoid morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposedMonoidMorphisms/article.tex --lean tests/GapComposedMonoidMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposedMonoidMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposedMonoidMorphisms "article.tex" "fnv1a64:0c5a15d6c90210a8" with GapComposedMonoidMorphisms.vocabulary
