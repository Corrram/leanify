import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity oplax transformation of a lax functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdentityOplaxOnLaxValues/article.tex --lean tests/GapIdentityOplaxOnLaxValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdentityOplaxOnLaxValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdentityOplaxOnLaxValues "article.tex" "fnv1a64:9e6677de2684a261" with GapIdentityOplaxOnLaxValues.vocabulary
