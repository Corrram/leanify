import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps on projective spectra.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectivePullbackPoints/article.tex --lean tests/GapProjectivePullbackPoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectivePullbackPoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectivePullbackPoints "article.tex" "fnv1a64:adfb76987b2c4193" with GapProjectivePullbackPoints.vocabulary
