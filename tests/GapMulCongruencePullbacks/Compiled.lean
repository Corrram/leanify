import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Quotients by pulled back congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulCongruencePullbacks/article.tex --lean tests/GapMulCongruencePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulCongruencePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulCongruencePullbacks "article.tex" "fnv1a64:35b8b96caa145468" with GapMulCongruencePullbacks.vocabulary
