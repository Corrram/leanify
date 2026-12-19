import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences from ring isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingIsoConversions/article.tex --lean tests/GapRingIsoConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingIsoConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingIsoConversions "article.tex" "fnv1a64:ad92ba3c32f3b65c" with GapRingIsoConversions.vocabulary
