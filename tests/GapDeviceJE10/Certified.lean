import GapDeviceJE10.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE10.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE10 "article.tex" using GapDeviceJE10.Proofs
