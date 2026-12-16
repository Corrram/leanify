import GapDeviceJE24.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE24.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE24 "article.tex" using GapDeviceJE24.Proofs
