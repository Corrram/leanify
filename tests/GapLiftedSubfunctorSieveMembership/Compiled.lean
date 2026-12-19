import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A value of a transformation into a lifted representable.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedSubfunctorSieveMembership/article.tex --lean tests/GapLiftedSubfunctorSieveMembership/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedSubfunctorSieveMembership.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedSubfunctorSieveMembership "article.tex" "fnv1a64:5c8484e5f439f197" with GapLiftedSubfunctorSieveMembership.vocabulary
