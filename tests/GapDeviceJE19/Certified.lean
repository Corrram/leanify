import GapDeviceJE19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE19 "article.tex" using GapDeviceJE19.Proofs
