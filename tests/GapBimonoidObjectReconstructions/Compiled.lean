import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bimonoid objects in braided categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBimonoidObjectReconstructions/article.tex --lean tests/GapBimonoidObjectReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBimonoidObjectReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBimonoidObjectReconstructions "article.tex" "fnv1a64:e0f519bdae6be643" with GapBimonoidObjectReconstructions.vocabulary
