import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Component indicators in the Laplacian kernel.
Regenerate the pin with

    lake exe leanify prepare tests/GapComponentLaplacianBasis/article.tex --lean tests/GapComponentLaplacianBasis/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComponentLaplacianBasis.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComponentLaplacianBasis "article.tex" "fnv1a64:217fbe3ed73c570b" with GapComponentLaplacianBasis.vocabulary
