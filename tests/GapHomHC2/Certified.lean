import GapHomHC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomHC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomHC2 "article.tex" using GapHomHC2.Proofs
