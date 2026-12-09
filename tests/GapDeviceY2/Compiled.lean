import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations about bundled bijections and embeddings (linear, ring, algebra, additive and multiplicative isomorphisms, continuous linear equivalences, homeomorphisms, measurable equivalences, isometries, order isomorphisms and embeddings, injections), said through the device of the map that the bundled object is: its inverse, named automorphisms, the nouns of such maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceY2/article.tex --lean tests/GapDeviceY2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceY2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceY2 "article.tex" "fnv1a64:76a29f4262be78e4" with GapDeviceY2.vocabulary
