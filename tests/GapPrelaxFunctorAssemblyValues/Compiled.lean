import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prelax functors from functors on hom categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrelaxFunctorAssemblyValues/article.tex --lean tests/GapPrelaxFunctorAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrelaxFunctorAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrelaxFunctorAssemblyValues "article.tex" "fnv1a64:cd6e96baf413e979" with GapPrelaxFunctorAssemblyValues.vocabulary
