import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associates and principal ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapAssociateIdealClasses/article.tex --lean tests/GapAssociateIdealClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAssociateIdealClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAssociateIdealClasses "article.tex" "fnv1a64:9357789de900a522" with GapAssociateIdealClasses.vocabulary
