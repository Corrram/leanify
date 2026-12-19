import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Testing joint equivalence of pairs of left fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPairedLeftFractionEquivalence/article.tex --lean tests/GapPairedLeftFractionEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPairedLeftFractionEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPairedLeftFractionEquivalence "article.tex" "fnv1a64:6c5c0c189d35728c" with GapPairedLeftFractionEquivalence.vocabulary
