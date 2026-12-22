import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse law for a commutative group object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeGroupInverseLaw/article.tex --lean tests/GapCommutativeGroupInverseLaw/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeGroupInverseLaw.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeGroupInverseLaw "article.tex" "fnv1a64:1d6ee0b77dc75d7c" with GapCommutativeGroupInverseLaw.vocabulary
