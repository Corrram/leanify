import GapDeviceJE42.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDeviceJE42.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDeviceJE42 "article.tex" using GapDeviceJE42.Proofs
