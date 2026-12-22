import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ages of ultrahomogeneous structure tests.
Regenerate the pin with

    lake exe leanify prepare tests/GapFraisseAgeClasses/article.tex --lean tests/GapFraisseAgeClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFraisseAgeClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFraisseAgeClasses "article.tex" "fnv1a64:5c475c789c929b20" with GapFraisseAgeClasses.vocabulary
