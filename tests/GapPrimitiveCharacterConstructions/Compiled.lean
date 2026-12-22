import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Primitive additive characters.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrimitiveCharacterConstructions/article.tex --lean tests/GapPrimitiveCharacterConstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrimitiveCharacterConstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrimitiveCharacterConstructions "article.tex" "fnv1a64:9da1000dc45589cf" with GapPrimitiveCharacterConstructions.vocabulary
