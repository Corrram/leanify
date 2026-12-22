import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The source of the Yoneda arrow of an element.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaElementBases/article.tex --lean tests/GapYonedaElementBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaElementBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaElementBases "article.tex" "fnv1a64:716b2c481f60f674" with GapYonedaElementBases.vocabulary
