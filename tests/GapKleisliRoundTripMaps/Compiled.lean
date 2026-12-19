import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the monad arrow map from the Kleisli adjunction.
Regenerate the pin with

    lake exe leanify prepare tests/GapKleisliRoundTripMaps/article.tex --lean tests/GapKleisliRoundTripMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKleisliRoundTripMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKleisliRoundTripMaps "article.tex" "fnv1a64:eaead5d43468117b" with GapKleisliRoundTripMaps.vocabulary
