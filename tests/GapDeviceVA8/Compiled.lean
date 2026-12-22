import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization maps of commutative monoids, written multiplicatively and additively (stage `devices`, 2026-12): the quotient of two elements and the lift of a homomorphism, said through the map and the submonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA8/article.tex --lean tests/GapDeviceVA8/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA8.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA8 "article.tex" "fnv1a64:cfefecf4720a8f5d" with GapDeviceVA8.vocabulary
