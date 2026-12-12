import GapHomHC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomHC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomHC3 "article.tex" using GapHomHC3.Proofs
