import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Points of a scheme as a sort indexed by the scheme (stage `devices`, 2026-12): the stalk and the residue field at a point, the maps that a morphism of schemes gives between them, the canonical morphisms of their spectra, and the fiber of a morphism at a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA10/article.tex --lean tests/GapDeviceVA10/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA10.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA10 "article.tex" "fnv1a64:3087131d070f9615" with GapDeviceVA10.vocabulary
