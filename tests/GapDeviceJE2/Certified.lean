import GapDeviceJE2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE2 "article.tex" using GapDeviceJE2.Proofs
