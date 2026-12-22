import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base of a contravariant Grothendieck comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoGrothendieckTransformationBases/article.tex --lean tests/GapCoGrothendieckTransformationBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoGrothendieckTransformationBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoGrothendieckTransformationBases "article.tex" "fnv1a64:4024739ec066203f" with GapCoGrothendieckTransformationBases.vocabulary
