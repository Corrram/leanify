import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An exponentiable morphism recovers the prescribed dependent product functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackPushforwardAdjunction/article.tex --lean tests/GapPullbackPushforwardAdjunction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackPushforwardAdjunction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackPushforwardAdjunction "article.tex" "fnv1a64:a37e3aa9ed14d332" with GapPullbackPushforwardAdjunction.vocabulary
