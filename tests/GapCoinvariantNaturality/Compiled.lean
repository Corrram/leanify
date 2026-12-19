import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of coinvariant projections and induction.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoinvariantNaturality/article.tex --lean tests/GapCoinvariantNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoinvariantNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoinvariantNaturality "article.tex" "fnv1a64:59143df6366ea51b" with GapCoinvariantNaturality.vocabulary
