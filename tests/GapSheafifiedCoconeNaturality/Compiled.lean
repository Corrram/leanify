import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the legs of a sheafified cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafifiedCoconeNaturality/article.tex --lean tests/GapSheafifiedCoconeNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafifiedCoconeNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafifiedCoconeNaturality "article.tex" "fnv1a64:1bec7a7a4747737e" with GapSheafifiedCoconeNaturality.vocabulary
