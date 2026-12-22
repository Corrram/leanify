import GapDeviceJE38.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE38.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE38 "article.tex" using GapDeviceJE38.Proofs
