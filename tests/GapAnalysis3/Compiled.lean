import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mathlib's classes of C*-algebras and of normed, lattice-ordered and locally convex spaces, and the convexity notions of subsets of a real normed space.
Regenerate the pin with

    lake exe leanify prepare tests/GapAnalysis3/article.tex --lean tests/GapAnalysis3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAnalysis3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAnalysis3 "article.tex" "fnv1a64:fcf7d46eb37d9ca3" with GapAnalysis3.vocabulary
