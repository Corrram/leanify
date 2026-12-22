import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences of continuous representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapContinuousRepresentationEquivalences/article.tex --lean tests/GapContinuousRepresentationEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapContinuousRepresentationEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapContinuousRepresentationEquivalences "article.tex" "fnv1a64:1c5976caf8fafd0a" with GapContinuousRepresentationEquivalences.vocabulary
