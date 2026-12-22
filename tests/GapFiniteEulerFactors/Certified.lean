import GapFiniteEulerFactors.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteEulerFactors.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteEulerFactors "article.tex" using GapFiniteEulerFactors.Proofs
