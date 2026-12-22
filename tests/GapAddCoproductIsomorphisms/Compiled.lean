import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associativity and units of coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddCoproductIsomorphisms/article.tex --lean tests/GapAddCoproductIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddCoproductIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddCoproductIsomorphisms "article.tex" "fnv1a64:87ebdd4cef2a7ba9" with GapAddCoproductIsomorphisms.vocabulary
