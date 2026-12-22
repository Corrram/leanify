import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homomorphisms of ordered sets said through the map (stage `devices`, 2026-12): lattice, join-semilattice, meet-semilattice, frame, complete lattice and complete join homomorphisms, and maps that are top-preserving or bottom-preserving.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA1/article.tex --lean tests/GapDeviceVA1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA1 "article.tex" "fnv1a64:93567733dceebb1b" with GapDeviceVA1.vocabulary
