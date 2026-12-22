import GapDeviceJE50.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE50.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE50 "article.tex" using GapDeviceJE50.Proofs
