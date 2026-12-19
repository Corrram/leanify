import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linearizations of group actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearizedPermutationRepresentations/article.tex --lean tests/GapLinearizedPermutationRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearizedPermutationRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearizedPermutationRepresentations "article.tex" "fnv1a64:7011c961179c24f3" with GapLinearizedPermutationRepresentations.vocabulary
