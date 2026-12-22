import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fibers of surjective group homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapSurjectionFibers/article.tex --lean tests/GapSurjectionFibers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSurjectionFibers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSurjectionFibers "article.tex" "fnv1a64:34a23d893ed8c17d" with GapSurjectionFibers.vocabulary
