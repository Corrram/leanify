import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left counit law for a commutative comonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeComonoidCounit/article.tex --lean tests/GapCommutativeComonoidCounit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeComonoidCounit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeComonoidCounit "article.tex" "fnv1a64:a7aaa406c1b7609a" with GapCommutativeComonoidCounit.vocabulary
