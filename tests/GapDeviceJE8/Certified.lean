import GapDeviceJE8.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE8.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE8 "article.tex" using GapDeviceJE8.Proofs
