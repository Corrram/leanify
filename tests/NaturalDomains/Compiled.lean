import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of functions on a part of the line: words about a point and about extrema, functions made
of functions, ranges of the argument, distributions and densities, and multiples (docs/writing.md).
A word that the vocabulary has for functions on the whole line is read on the domain of the
function, or it is not read. After editing the article, run

    lake exe leanify prepare tests/NaturalDomains/article.tex --lean tests/NaturalDomains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and eleven fields. -/
def NaturalDomains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "calculus", "optimization", "distributions", "densities", "information",
    "stochasticorders", "randomvariables"]

#leanify_article NaturalDomains "article.tex" "fnv1a64:cf6c432055e7f8d0" with NaturalDomains.vocabulary
