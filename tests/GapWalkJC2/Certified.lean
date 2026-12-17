import GapWalkJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapWalkJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapWalkJC2 "article.tex" using GapWalkJC2.Proofs
