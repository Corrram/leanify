import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Intertwining maps of two representations, each given by its family of linear maps (stage `devices`, 2026-12); and the maps of ordered monoids that Mathlib bundles, said by the nouns and adjectives that the field has.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceVA11/article.tex --lean tests/GapDeviceVA11/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceVA11.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceVA11 "article.tex" "fnv1a64:608008482a3cfb94" with GapDeviceVA11.vocabulary
