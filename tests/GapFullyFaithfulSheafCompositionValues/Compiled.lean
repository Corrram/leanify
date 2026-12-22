import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of sheaf morphisms by fully faithful composition.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullyFaithfulSheafCompositionValues/article.tex --lean tests/GapFullyFaithfulSheafCompositionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullyFaithfulSheafCompositionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullyFaithfulSheafCompositionValues "article.tex" "fnv1a64:89be039d867ad5bf" with GapFullyFaithfulSheafCompositionValues.vocabulary
