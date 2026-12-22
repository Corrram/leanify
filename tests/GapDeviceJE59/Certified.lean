import GapDeviceJE59.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE59.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE59 "article.tex" using GapDeviceJE59.Proofs
