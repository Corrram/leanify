import GapHomHC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomHC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomHC1 "article.tex" using GapHomHC1.Proofs
