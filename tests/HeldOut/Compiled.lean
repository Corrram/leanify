import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of readings found by rewriting held-out arXiv articles: the result that a proof titled
`Proof of \cref{…}` proves, a variable with `\neq` in a `Let`, the marks of list items, the domain
of a definition with parameters, limits as hypotheses, and conditions joined by commas after
`such that`. After editing the article, run

    lake exe leanify prepare tests/HeldOut/article.tex --lean tests/HeldOut/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `realfunctions`, `calculus` and `series`. -/
def HeldOut.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["realfunctions", "calculus", "series"]

#leanify_article HeldOut "article.tex" "fnv1a64:6769c91333c21f23" with HeldOut.vocabulary
