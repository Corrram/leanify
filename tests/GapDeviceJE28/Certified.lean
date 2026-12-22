import GapDeviceJE28.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE28.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE28 "article.tex" using GapDeviceJE28.Proofs
