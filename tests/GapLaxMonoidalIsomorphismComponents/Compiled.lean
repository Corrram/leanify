import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assembling an isomorphism of lax monoidal functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxMonoidalIsomorphismComponents/article.tex --lean tests/GapLaxMonoidalIsomorphismComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxMonoidalIsomorphismComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxMonoidalIsomorphismComponents "article.tex" "fnv1a64:e4bbd47317ef55c9" with GapLaxMonoidalIsomorphismComponents.vocabulary
