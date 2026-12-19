import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functorial cohomology sequences of abelian sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafLongSequenceFunctorValues/article.tex --lean tests/GapSheafLongSequenceFunctorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafLongSequenceFunctorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafLongSequenceFunctorValues "article.tex" "fnv1a64:e1f545c718a99968" with GapSheafLongSequenceFunctorValues.vocabulary
