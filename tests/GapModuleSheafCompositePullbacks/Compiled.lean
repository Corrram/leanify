import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback along composites.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafCompositePullbacks/article.tex --lean tests/GapModuleSheafCompositePullbacks/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafCompositePullbacks.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafCompositePullbacks "article.tex" "fnv1a64:2694166ac1ef8836" with GapModuleSheafCompositePullbacks.vocabulary
