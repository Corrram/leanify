import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The cartesian pairing equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianPairingEquivalences/article.tex --lean tests/GapCartesianPairingEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianPairingEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianPairingEquivalences "article.tex" "fnv1a64:abe6ad80eeced331" with GapCartesianPairingEquivalences.vocabulary
