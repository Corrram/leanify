import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (wave 3 of full Mathlib support, 2026-12-10) said with the sorts of batch KN (polynomials in several variables, `WithTop`, unordered pairs): the constant coefficient, expansion, homogeneous and weighted homogeneous components, symmetric polynomials, subspaces of polynomials, zero loci and vanishing ideals, renaming of variables, evaluation in an algebra, the coefficientwise image under a ring homomorphism; the order of a meromorphic function, the functions of Nevanlinna theory, stopped values and first hitting times, polar coordinates, the radial contraction onto the unit ball, the order in a discrete valuation ring, adjacency in a line graph.
Regenerate the pin with

    lake exe leanify prepare tests/GapMiscMP3/article.tex --lean tests/GapMiscMP3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMiscMP3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types", "complex"]

#leanify_article GapMiscMP3 "article.tex" "fnv1a64:248f5a6b67dbf3df" with GapMiscMP3.vocabulary
