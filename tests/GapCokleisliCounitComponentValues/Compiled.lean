import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of the comonad counit.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokleisliCounitComponentValues/article.tex --lean tests/GapCokleisliCounitComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokleisliCounitComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokleisliCounitComponentValues "article.tex" "fnv1a64:ca2f8654a073ba33" with GapCokleisliCounitComponentValues.vocabulary
