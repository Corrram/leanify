import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a composite in the contravariant Grothendieck construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoGrothendieckPseudofunctorBaseMap/article.tex --lean tests/GapCoGrothendieckPseudofunctorBaseMap/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoGrothendieckPseudofunctorBaseMap.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoGrothendieckPseudofunctorBaseMap "article.tex" "fnv1a64:53a06b098b6b8ebd" with GapCoGrothendieckPseudofunctorBaseMap.vocabulary
