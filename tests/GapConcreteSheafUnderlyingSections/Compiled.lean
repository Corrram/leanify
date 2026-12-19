import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the underlying sheaf of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteSheafUnderlyingSections/article.tex --lean tests/GapConcreteSheafUnderlyingSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteSheafUnderlyingSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteSheafUnderlyingSections "article.tex" "fnv1a64:8dd46b1805cebc1b" with GapConcreteSheafUnderlyingSections.vocabulary
