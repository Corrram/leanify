import GapDeviceJE49.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE49.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE49 "article.tex" using GapDeviceJE49.Proofs
