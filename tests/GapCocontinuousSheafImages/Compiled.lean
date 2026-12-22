import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pushforward by a cocontinuous functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapCocontinuousSheafImages/article.tex --lean tests/GapCocontinuousSheafImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCocontinuousSheafImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCocontinuousSheafImages "article.tex" "fnv1a64:a84644f271bc59f1" with GapCocontinuousSheafImages.vocabulary
