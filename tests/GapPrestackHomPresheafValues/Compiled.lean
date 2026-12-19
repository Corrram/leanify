import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presheaf of morphisms of a prestack.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrestackHomPresheafValues/article.tex --lean tests/GapPrestackHomPresheafValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrestackHomPresheafValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrestackHomPresheafValues "article.tex" "fnv1a64:0690ac7808ed77fd" with GapPrestackHomPresheafValues.vocabulary
