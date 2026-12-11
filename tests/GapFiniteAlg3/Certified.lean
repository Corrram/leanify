import GapFiniteAlg3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteAlg3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteAlg3 "article.tex" using GapFiniteAlg3.Proofs
