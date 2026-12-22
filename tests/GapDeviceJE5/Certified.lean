import GapDeviceJE5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE5 "article.tex" using GapDeviceJE5.Proofs
