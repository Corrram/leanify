import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivariant maps over one group, written multiplicatively and additively, and homomorphisms of graded rings, said by an adjective of the map and the two gradings (stage `devices`, 2026-12).
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA3/article.tex --lean tests/GapDeviceVA3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA3 "article.tex" "fnv1a64:a47b4cd5330339e1" with GapDeviceVA3.vocabulary
