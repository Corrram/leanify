import GapDeviceJE7.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE7.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE7 "article.tex" using GapDeviceJE7.Proofs
