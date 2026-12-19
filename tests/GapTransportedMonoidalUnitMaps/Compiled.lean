import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit comparison of a transported monoidal functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedMonoidalUnitMaps/article.tex --lean tests/GapTransportedMonoidalUnitMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedMonoidalUnitMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedMonoidalUnitMaps "article.tex" "fnv1a64:8661c46d761de251" with GapTransportedMonoidalUnitMaps.vocabulary
