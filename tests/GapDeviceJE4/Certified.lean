import GapDeviceJE4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE4 "article.tex" using GapDeviceJE4.Proofs
