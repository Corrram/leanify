import GapFiniteEulerSums.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteEulerSums.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteEulerSums "article.tex" using GapFiniteEulerSums.Proofs
