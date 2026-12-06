import GapArithmetic3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapArithmetic3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapArithmetic3 "article.tex" using GapArithmetic3.Proofs
