import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The initial component of a successor sequence isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrowSequenceSuccessorIsomorphisms/article.tex --lean tests/GapArrowSequenceSuccessorIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrowSequenceSuccessorIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrowSequenceSuccessorIsomorphisms "article.tex" "fnv1a64:6a5dc94d7b24e050" with GapArrowSequenceSuccessorIsomorphisms.vocabulary
