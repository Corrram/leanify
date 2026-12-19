import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bifunctor shifts in each variable.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorShiftInterchange/article.tex --lean tests/GapBifunctorShiftInterchange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorShiftInterchange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorShiftInterchange "article.tex" "fnv1a64:7ec404c0fa7049ec" with GapBifunctorShiftInterchange.vocabulary
