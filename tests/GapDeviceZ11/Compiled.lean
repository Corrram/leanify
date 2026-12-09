import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger whose Mathlib declarations take or give a substructure, an element of a subset or a filter (wave 1 of full Mathlib support, 2026-12-09): substructures as subsets with a property (subgroups, ideals, submodules, subalgebras, intermediate fields, ...), maps and relations on a subset as maps and relations on the type, and filters as sets of subsets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceZ11/article.tex --lean tests/GapDeviceZ11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceZ11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceZ11 "article.tex" "fnv1a64:3041c3d4c7598ae6" with GapDeviceZ11.vocabulary
