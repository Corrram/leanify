import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of sections of the presheaf of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafHomSectionComponentValues/article.tex --lean tests/GapPresheafHomSectionComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafHomSectionComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafHomSectionComponentValues "article.tex" "fnv1a64:31b6ea380d58138d" with GapPresheafHomSectionComponentValues.vocabulary
