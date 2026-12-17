import GapDeviceJE45.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE45.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE45 "article.tex" using GapDeviceJE45.Proofs
