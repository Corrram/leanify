import GapHomHD1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomHD1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomHD1 "article.tex" using GapHomHD1.Proofs
