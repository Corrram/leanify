import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Minimal vocabularies of whole theories: manifolds with corners and charted spaces, plots of diffeological spaces, first-order structures, Witt vectors by their coefficients, root pairings by their roots, multigraphs, a zero or a one adjoined, orthocentric systems, convex spaces over an ordered ring.
Regenerate the pin with

    lake exe leanify prepare tests/GapTheories2/article.tex --lean tests/GapTheories2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTheories2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTheories2 "article.tex" "fnv1a64:3115341643e5ec10" with GapTheories2.vocabulary
