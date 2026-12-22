import GapDescentMorphismValue.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDescentMorphismValue.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDescentMorphismValue "article.tex" using GapDescentMorphismValue.Proofs
