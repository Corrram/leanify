import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib declarations with an argument or a result of a bundled type said of the objects of the article: standard smooth ring homomorphisms, norm-nonincreasing maps, absolute values and valuations as maps into ordered values, semisimple endomorphisms of modules and their generalized eigenspaces, the quadratic character of a finite field, the valuation of a valued ring, and the least and greatest fixed points of a monotone map as an infimum and a supremum.
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceX5/article.tex --lean tests/GapDeviceX5/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceX5.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceX5 "article.tex" "fnv1a64:3a8f98b40a744d41" with GapDeviceX5.vocabulary
