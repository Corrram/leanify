import GapFiniteAlg1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteAlg1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteAlg1 "article.tex" using GapFiniteAlg1.Proofs
