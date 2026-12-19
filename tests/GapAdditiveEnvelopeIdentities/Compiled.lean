import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Matrices of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveEnvelopeIdentities/article.tex --lean tests/GapAdditiveEnvelopeIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveEnvelopeIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveEnvelopeIdentities "article.tex" "fnv1a64:155f06ad7c985474" with GapAdditiveEnvelopeIdentities.vocabulary
