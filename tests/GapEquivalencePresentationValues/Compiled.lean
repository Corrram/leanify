import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presentation arrow of an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapEquivalencePresentationValues/article.tex --lean tests/GapEquivalencePresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEquivalencePresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEquivalencePresentationValues "article.tex" "fnv1a64:e4f6b94cfa0b59e9" with GapEquivalencePresentationValues.vocabulary
