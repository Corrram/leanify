import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associativity and units of coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulCoproductIsomorphisms/article.tex --lean tests/GapMulCoproductIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulCoproductIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulCoproductIsomorphisms "article.tex" "fnv1a64:b7d9b1e4cb4db7e1" with GapMulCoproductIsomorphisms.vocabulary
