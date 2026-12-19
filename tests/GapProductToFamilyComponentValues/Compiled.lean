import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The product of all arrows to objects with a property.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductToFamilyComponentValues/article.tex --lean tests/GapProductToFamilyComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductToFamilyComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductToFamilyComponentValues "article.tex" "fnv1a64:646e14bea1120bc2" with GapProductToFamilyComponentValues.vocabulary
