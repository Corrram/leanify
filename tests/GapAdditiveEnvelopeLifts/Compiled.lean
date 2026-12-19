import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extensions to additive envelopes.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveEnvelopeLifts/article.tex --lean tests/GapAdditiveEnvelopeLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveEnvelopeLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveEnvelopeLifts "article.tex" "fnv1a64:f4ad9aab0e25373a" with GapAdditiveEnvelopeLifts.vocabulary
