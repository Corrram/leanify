import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Carrier component of an internal commutative group isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalCommutativeGroupIsomorphisms/article.tex --lean tests/GapInternalCommutativeGroupIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalCommutativeGroupIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalCommutativeGroupIsomorphisms "article.tex" "fnv1a64:2bb953a1d60a66bd" with GapInternalCommutativeGroupIsomorphisms.vocabulary
