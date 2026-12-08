import GapFiniteAlg2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteAlg2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteAlg2 "article.tex" using GapFiniteAlg2.Proofs
