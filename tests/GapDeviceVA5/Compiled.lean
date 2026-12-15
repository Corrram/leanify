import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homomorphisms of Lie modules, of graphs and of relations, said through the map (stage `devices`, 2026-12); an isomorphism of graphs is a bijection that is adjacency-embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA5/article.tex --lean tests/GapDeviceVA5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA5 "article.tex" "fnv1a64:6e4e1458467b301e" with GapDeviceVA5.vocabulary
