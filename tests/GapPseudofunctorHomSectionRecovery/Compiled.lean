import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a fiber morphism from the Hom presheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudofunctorHomSectionRecovery/article.tex --lean tests/GapPseudofunctorHomSectionRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudofunctorHomSectionRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudofunctorHomSectionRecovery "article.tex" "fnv1a64:fb8ba0f69a387f31" with GapPseudofunctorHomSectionRecovery.vocabulary
