import GapWalkJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWalkJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWalkJC1 "article.tex" using GapWalkJC1.Proofs
