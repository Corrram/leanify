import GapDeviceJE55.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE55.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE55 "article.tex" using GapDeviceJE55.Proofs
