import GapHomHD2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomHD2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomHD2 "article.tex" using GapHomHD2.Proofs
