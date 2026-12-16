import GapDeviceJE20.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE20.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE20 "article.tex" using GapDeviceJE20.Proofs
