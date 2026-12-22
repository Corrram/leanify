import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks of locally constant sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalConstantPullbacks/article.tex --lean tests/GapLocalConstantPullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalConstantPullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalConstantPullbacks "article.tex" "fnv1a64:166a08cc1cdfa27f" with GapLocalConstantPullbacks.vocabulary
