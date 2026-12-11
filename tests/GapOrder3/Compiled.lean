import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): chains (superchains, successor chains, the Hausdorff maximal chain, the chain closure), pointwise meets and joins of sets, the order radical, maximal subobjects of a Jordan-Hölder lattice, regular cardinal orders, coverings by translates, approximate subgroups, the Ruzsa-Szemerédi number, UV-compressions and sets of Boolean generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrder3/article.tex --lean tests/GapOrder3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrder3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrder3 "article.tex" "fnv1a64:e128ff960368c9f0" with GapOrder3.vocabulary
