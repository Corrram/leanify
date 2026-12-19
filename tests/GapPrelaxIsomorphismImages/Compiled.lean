import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a mapped two-isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrelaxIsomorphismImages/article.tex --lean tests/GapPrelaxIsomorphismImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrelaxIsomorphismImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrelaxIsomorphismImages "article.tex" "fnv1a64:7097d942b1fe2235" with GapPrelaxIsomorphismImages.vocabulary
