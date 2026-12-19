import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing semigroup and magma homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSemigroupCompositeImages/article.tex --lean tests/GapSemigroupCompositeImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSemigroupCompositeImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSemigroupCompositeImages "article.tex" "fnv1a64:1b3e38849f59ba32" with GapSemigroupCompositeImages.vocabulary
